import {
  bytes as cborBytes, onceId, encodeFinding, encodeLedgerCbor, encodeLedgerImport, encodeResourceDescriptor, encodeTransitionIntent, FINDING, fromHex, MAX_PART_BYTES, record, sha256, statementDigest, statementType, toHex, U64_MAX, utf8,
  type Capability, type CapabilitySpec, type ImportedRow, type IntentBody, type PredicateTarget, type Ownership, type Redeemer, type SignedStatement, type VersionedObject, type TransitionIntent,
} from '@chronolog-ledger/core'
import { Bytes32Ty, U64Ty, UnitTy } from '@chronolog-ledger/crl-ref'
import {
  accountOf, allow, and, approve, asTreasury, buildIntent, escrow, ESCROW_RELEASE_SCOPE, forDays, guardedBy, id, lockEscrow, no, not, office, officeOf, or, passOn, pay as payment, payAll, policyOf, predicate, principalOf, reject, revoke as revoking, rules, settleEscrow,
  signEscrowAgreement, signStatement, treasury, treasuryOf, tx, u256, yes,
  type Cap, type EscrowAgreement, type Imported, type Judged, type IntentPlan, type NamedUse, type NewOutput, type RowTo, type Signer, type Taking,
} from '@chronolog-ledger/kit'
import { capability, owned } from '@chronolog-ledger/kit/testing'
import { SourceLedger, type AttestedState, type Carried, type CarryOptions } from './source-ledger.js'
import {
  alice, bob, by, bySort, bytesOf, carol, dave, descriptor, destroy, destroyUnit, encode, fixed, fixtureSigner, genesisObject, give, has, LEDGER, make, makeUnit, random, Scenario, SIGNERS, unit, unitId, type Asset, type Holding, type Random, type Start, type StepOptions,
} from './ledger-fixtures.js'

/**
 * The transitions the parity suites run through every engine: each refusal a stage can give beside a
 * transition that differs from it in one thing, escrow, delegated acts, and generated ones. Deals of more
 * than payments are in `row-scenarios.ts`.
 */
export const MAX_U256 = 2n ** 256n - 1n
const MOST = 2n ** 128n - 1n
const UNIT = encode({ _unit: true })
const spec = statementType('chronolog-ledger/conformance/note/v1')

/** A predicate that is no part of any feature: accept when the transition has as many outputs as the redeemer says. */
export const counting = predicate(UnitTy, U64Ty, (_datum, count) => rules([tx.outputs.length().eq(count), 7]))
/**
 * A pot that gives away half of what it has at a time, and nothing of anyone else's in the same
 * transition. It is only read, and reads every field a predicate sees of an account.
 */
export const halving = predicate(Bytes32Ty, UnitTy, resource => tx.target.cases({ Take: i => tx.takes.at(i).match(reject(20), t => rules(
  [and(t.get('resourceId').eq(resource), tx.accounts.any(a => and(a.get('owner').eq(t.get('by')), a.get('resourceId').eq(resource),
    a.get('takenOut').add(a.get('takenOut')).has(twice => a.get('balance').has(b => twice.le(b)))))), 21],
  [tx.accounts.every(a => or(a.get('owner').eq(t.get('by')), a.get('takenOut').eq(u256(0n)))), 22],
  [tx.accounts.any(a => and(a.get('owner').eq(t.get('by')), a.get('paidIn').eq(u256(0n)), a.get('object').has(o => principalOf(o).eq(t.get('by'))))), 23])) }, reject(20)))
export const gate = guardedBy(counting.ref)

/**
 * Alice issues money, art, a capped and a governed asset and may make 100 of them in all. She has 100 usd and two pieces of art, Carol 20 usd, Bob
 * 7 gold, and a contract 9 usd and 4 gold.
 */
export function world() {
  const usd = descriptor(alice, 'usd'), art = descriptor(alice, 'art', { kind: 'non-fungible' }), tin = descriptor(alice, 'tin')
  const capped = descriptor(alice, 'capped', { mintedBy: 'issuer', maxSupply: 50n })
  const governed = descriptor(alice, 'governed', { program: counting.ref }), gold = descriptor(bob, 'gold', { mintedBy: 'nobody' })
  const ids = [usd, art, capped, governed].map(d => d.resourceId).sort(bySort)
  const deed = genesisObject('deed', { ownership: owned(alice), datum: encode({ of: 'a house' }) }), lease = genesisObject('lease', { ownership: owned(alice) })
  const mint = genesisObject('mint', { ownership: owned(alice), capability: capability(alice, { kind: 'MintCap', resourceIds: ids },
    { delegationDepth: 2, limits: { total: 100n, perTx: 60n, period: null } }) })
  const pass = genesisObject('pass', { ownership: owned(alice), capability: capability(alice, acting(alice.principalId)) })
  const note = genesisObject('note', { ownership: { kind: 'nobody' }, datum: encode({ says: 'hello' }) })
  const locked = genesisObject('locked', { ownership: gate, datum: UNIT })
  const genesis = { programs: [escrow, counting.program], resources: [usd, art, capped, governed, tin, gold], objects: [deed, lease, mint, pass, note, locked],
    accounts: [has(alice, usd, 100n), has(carol, usd, 20n), has(bob, gold, 7n), has(accountOf(locked), usd, 9n), has(accountOf(locked), gold, 4n),
      ...[1, 2].map(n => ({ ...has(alice, art, 1n), unit: unitId(n) }))] } satisfies Start
  return { usd, art, capped, governed, tin, gold, deed, lease, mint, pass, note, locked, genesis }
}
type World = ReturnType<typeof world>
type ActSpec = Extract<CapabilitySpec, { kind: 'ActCap' }>
const acting = (grantor: Uint8Array, more: Partial<ActSpec> = {}): ActSpec => ({ kind: 'ActCap', grantor, scope: 'act', targetObjectId: null, boundDigest: null, ...more })
const to = (who: Signer): NewOutput => ({ ownership: owned(who) })
/** Alice pays Bob from the 100 she has. */
const pay = (w: World, ...amounts: bigint[]): IntentPlan => ({ ...by(alice), takes: amounts.map(n => give(alice, w.usd, n, bob)) })
/** Alice's deed goes to her once more. */
const redone = (w: World): IntentPlan => ({ ...by(alice), inputs: [{ object: w.deed }], outputs: [to(alice)] })
const statement = (payload: unknown, signers: readonly Signer[], more: Partial<typeof LEDGER> = {}) => signStatement({ ...LEDGER, ...more }, spec, encode(payload), signers)
const times = <T>(n: number, f: (i: number) => T) => Array.from({ length: n }, (_, i) => f(i))
const some = (n: number) => times(n, i => sha256(utf8('some ' + i))).sort(bySort)
const nothing: IntentPlan = { ...by(alice), outputs: [to(alice)] }
const none = { total: null, perTx: null, period: null }

/** Stages 0 to 2: decoding, the intent's shape and bounds, and every signature. */
function syntax(): Scenario[] {
  const w = world(), s = new Scenario('syntax', w.genesis), good = pay(w, 100n), deed = redone(w)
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
  s.run('before its window', { ...good, validFromMs: s.now + 1n }, 'bounds:invalid_window@1')
  s.run('after its window', { ...good, validUntilMs: s.now - 1n }, 'bounds:invalid_window@1')

  bad('a datum of 4,097 bytes', 'bounds:exceeded@1', b => { b.proposedOutputs[0]!.datum = encode(new Uint8Array(4094)) }, deed)
  bad('redeemers that sum to more fuel than the ledger lets one use', 'bounds:exceeded@1', b => { for (const o of b.proposedOutputs) o.redeemer = { value: UNIT, fuelLimit: s.binding.maxFuel / 2n } }, { ...deed, outputs: [to(alice), to(bob)] })
  bad('redeemers that sum to more than 2^64', 'bounds:exceeded@1', b => { for (const o of b.proposedOutputs) o.redeemer = { value: UNIT, fuelLimit: 2n ** 63n } }, { ...deed, outputs: [to(alice), to(bob)] })
  bad('33 inputs', 'bounds:exceeded@1', b => { b.consumedInputs = some(33).map(objectId => ({ object: { holder: fixed(1), objectId, version: 0n }, redeemer: null })) })
  bad('33 references', 'bounds:exceeded@1', b => { b.readOnlyRefs = some(33).map(objectId => ({ kind: 'object', objectRef: { holder: fixed(1), objectId, version: 0n } })) })
  bad('17 statements', 'bounds:exceeded@1', b => { b.readOnlyRefs = some(17).map(digest => ({ kind: 'statement', digest })) })
  bad('9 imports', 'bounds:exceeded@1', b => { b.readOnlyRefs = some(9).map(importId => ({ kind: 'import', importId, target: { kind: 'supply', index: 0 } })) })
  bad('33 outputs', 'bounds:exceeded@1', b => { b.proposedOutputs = times(33, () => b.proposedOutputs[0]!) }, deed)
  bad('33 uses', 'bounds:exceeded@1', b => {
    b.capabilityUses = times(33, () => ({ capRef: { giver: fixed(1), objectId: fixed(1), version: 0n }, use: { kind: 'mint', takeIndex: 0 } })) })
  bad('33 revocations', 'bounds:exceeded@1', b => { b.revocations = some(33).map(id => ({ id, giver: fixed(1), redeemer: null })) })
  bad('9 definitions', 'bounds:exceeded@1', b => { b.definitions = times(9, i => descriptor(alice, 'd' + i)) })
  bad('5 programs', 'bounds:exceeded@1', b => { b.programs = times(5, () => UNIT) })
  s.run('17 signers', good, 'bounds:exceeded@1', { tamper: i => ({ body: { ...i.body, requiredSigners: some(17) }, signatures: times(17, () => i.signatures[0]!) }) })

  const both: IntentPlan = { ...good, signers: [alice.principalId, bob.principalId] }, shape = 'intent:malformed_inputs@1'
  s.run('nobody signs and nothing is consumed', { signers: [], outputs: [to(alice)] }, 'once:not_by_its_account@5')
  bad('signers out of order', shape, b => { b.requiredSigners.reverse() }, both)
  bad('a signer twice', shape, b => { b.requiredSigners = [alice.principalId, alice.principalId] })
  s.run('a signature too many', good, shape, { tamper: i => ({ ...i, signatures: [...i.signatures, ...i.signatures] }) })
  s.run('no signature', good, shape, { tamper: i => ({ ...i, signatures: [] }) })
  bad('inputs out of order', shape, b => { b.consumedInputs.reverse() }, { ...deed, inputs: [{ object: w.deed }, { object: w.lease }] })
  bad('an input twice', shape, b => { b.consumedInputs.push(b.consumedInputs[0]!) }, deed)
  bad('a statement twice', shape, b => { b.readOnlyRefs = times(2, () => ({ kind: 'statement', digest: fixed(3) })) })
  bad('revocations out of order', shape, b => { b.revocations = some(2).reverse().map(id => ({ id, giver: fixed(1), redeemer: null })) })
  bad('a successor of no input', shape, b => { b.proposedOutputs[0]!.identity = { kind: 'successor', inputIndex: 1 } }, deed)
  bad('two successors of one input', shape, b => { for (const o of b.proposedOutputs) o.identity = { kind: 'successor', inputIndex: 0 } }, { ...deed, outputs: [to(alice), to(bob)] })
  bad('a datum naming no output', shape, b => { b.proposedOutputs[0]!.datum = encode([{ kind: 'outputOrdinal', index: 1n }]) }, deed)
  bad('a datum naming an output and more', shape, b => { b.proposedOutputs[0]!.datum = encode({ kind: 'outputOrdinal', index: 0n, more: 1n }) }, deed)
  bad('a datum that outgrows its bound when resolved', 'bounds:exceeded@1', b => {
    b.proposedOutputs[0]!.datum = encode([{ kind: 'outputOrdinal', index: 0n }, new Uint8Array(4040)]) }, deed)
  bad('the successor of the last version', 'object:version_overflow@1', b => {
    b.consumedInputs[0]!.object.version = U64_MAX; b.proposedOutputs[0]!.identity = { kind: 'successor', inputIndex: 0 } }, deed)

  const issue = (name: string, code: string, c: Capability) => s.run(name, { ...by(alice), outputs: [{ ...to(alice), capability: c }] }, code)
  const act = acting(alice.principalId), mints = (resourceIds: Uint8Array[]): CapabilitySpec => ({ kind: 'MintCap', resourceIds }), limits = none, malformed = 'capability:malformed@1'
  issue('a total of nothing', malformed, capability(alice, act, { limits: { ...limits, total: 0n } }))
  issue('nothing each time', malformed, capability(alice, act, { limits: { ...limits, perTx: 0n } }))
  issue('a period without length', malformed, capability(alice, act, { limits: { ...limits, period: { lengthMs: 0n, amount: 1n } } }))
  issue('nothing each period', malformed, capability(alice, act, { limits: { ...limits, period: { lengthMs: 1n, amount: 0n } } }))
  issue('an act without a scope', malformed, capability(alice, { ...act, scope: '' }))
  issue('a scope of 65 bytes', malformed, capability(alice, { ...act, scope: 'é'.repeat(32) + 'x' }))
  issue('a capability over nothing', malformed, capability(alice, mints([])))
  issue('resources out of order', malformed, capability(alice, mints(some(2).reverse())))
  issue('17 resources', malformed, capability(alice, mints(some(17))))
  issue('nine ancestors', malformed, capability(alice, act, { lineage: some(9) }))

  const once = { id: onceId(null, new Uint8Array(28).fill(77)) }, cross = [{ ...to(bob), datum: encode([{ kind: 'outputOrdinal', index: 1n }]) }, to(bob)]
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
  a.run('a revoked signer', { ...good, ...by(alice, dave) }, 'auth:revoked@2')
  a.run('a changed signature', good, 'auth:invalid_signature@2', { tamper: i => ({ ...i, signatures: i.signatures.map(x => flip(x!)) }) })
  a.run('the signature of another transition', good, 'auth:invalid_signature@2', { tamper: i => ({ ...i, signatures: a.signed(pay(w, 99n)).signatures }) })
  // Who signed the entry has signed what it holds, and brings the key for that. Everybody else signs the body
  const all = SIGNERS.map(s => s.publicKey), empty = (i: TransitionIntent) => ({ ...i, signatures: i.signatures.map(() => null) })
  a.run('entered by its signer', nothing, 'accepted', { author: alice.publicKey, keys: [] })
  a.run('entered by one of its signers', { ...nothing, signers: both.signers }, 'accepted', { author: bob.publicKey, keys: [alice.publicKey] })
  a.run('entered by somebody else', nothing, 'accepted', { author: bob.publicKey, keys: [alice.publicKey] })
  a.run('entered by its signer, whose key comes twice', nothing, 'accepted', { author: alice.publicKey, keys: all })
  a.run('entered by its signer and signed once more', good, 'auth:signed_twice@2', { author: alice.publicKey, tamper: () => a.signed(good) })
  a.run('unsigned, entered by somebody else', good, 'auth:not_signed@2', { author: bob.publicKey, tamper: empty })
  a.run('unsigned, entered by nobody known', good, 'auth:not_signed@2', { tamper: empty })
  a.run('entered by one of its signers, unsigned by the other', { ...nothing, signers: both.signers }, 'auth:not_signed@2', { author: alice.publicKey, tamper: empty })
  a.run('entered by a revoked signer', { ...good, ...by(alice, dave) }, 'auth:revoked@2', { author: dave.publicKey })
  a.run('a statement of who entered it', { ...nothing, statements: [statement(['yes'], [alice])] }, 'accepted', { author: alice.publicKey, keys: [] })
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
  const w = world(), s = new Scenario('references', w.genesis), good = redone(w)
  s.run('a version that is not live', good, 'object:not_found@3', { edit: b => { b.consumedInputs[0]!.object.version = 1n } })
  s.run('no such object', good, 'object:not_found@3', { edit: b => { b.consumedInputs[0]!.object.objectId = fixed(99) } })
  s.run('no such reference', { ...good, refs: [{ ...w.note, objectId: fixed(99) }] }, 'object:not_found@3')
  s.run('an input also referenced', { ...good, refs: [w.deed] }, 'intent:malformed_inputs@3')
  s.run('a reference twice', { ...good, refs: [w.note, w.note] }, 'intent:malformed_inputs@3')
  s.run('an import the fact does not carry', good, 'import:mismatch@3', { edit: b => { b.readOnlyRefs = [{ kind: 'import', importId: fixed(5), target: { kind: 'input', index: 0 } }] } })
  s.run('an immutable object consumed', { ...nothing, inputs: [{ object: w.note }] }, 'object:immutable_consumed@3')
  s.run('an immutable successor', { ...good, outputs: [{ ownership: { kind: 'nobody' }, successorOf: w.deed }] }, 'object:invalid_version@3')
  s.run('another\'s object', { ...good, signers: [bob.principalId] }, 'auth:missing_owner_signature@3')
  s.run('another\'s capability', { signers: [bob.principalId], inputs: [{ object: w.mint }] }, 'auth:missing_owner_signature@3')
  const unknown = guardedBy(fixed(7))
  s.run('an output under a program the ledger lacks', { ...good, outputs: [{ ownership: unknown }] }, 'predicate:unknown_program@3')
  s.run('a program where the binding is closed', { ...nothing, programs: [counting.program] }, 'predicate:programs_closed@3')

  const define = (name: string, code: string, d: ReturnType<typeof descriptor>, by = alice) => s.run(name, { signers: [by.principalId], definitions: [d] }, code)
  const euro = descriptor(bob, 'euro'), invalid = 'resource:invalid_descriptor@3'
  define('units with decimals', invalid, { ...euro, kind: 'non-fungible', displayDecimals: 2 }, bob)
  define('a supply for a predicate to decide, and no predicate', invalid, { ...euro, mintedBy: 'program' }, bob)
  define('of another log', invalid, { ...euro, originLogId: fixed(2) }, bob)
  define('of another domain', invalid, { ...euro, originDomainId: 'other' }, bob)
  define('not signed by its issuer', 'resource:issuer_unsigned@3', euro)
  define('defined before', 'resource:already_defined@3', w.usd)
  s.run('defined twice', { signers: [bob.principalId], definitions: [euro, euro] }, 'resource:already_defined@3')
  define('under a program the ledger lacks', 'predicate:unknown_program@3', { ...euro, program: fixed(7) }, bob)
  s.run('a definition with its first supply', { signers: [bob.principalId], definitions: [euro], takes: [make(euro, 5n, bob)] })
  define('defined by the transition before', 'resource:already_defined@3', euro, bob)
  const [next] = s.run('a successor', { ...good, outputs: [{ ...to(alice), successorOf: w.deed }] })
  s.run('its predecessor', good, 'object:already_consumed@3')
  s.run('its predecessor as a reference', { ...nothing, refs: [w.deed] }, 'object:not_found@3')
  s.run('the successor', { ...good, inputs: [{ object: next! }] })
  s.run('the successor again', { ...good, inputs: [{ object: next! }], outputs: [to(carol)] }, 'object:already_consumed@3')

  const open = new Scenario('open to programs', { ...w.genesis, programs: [counting.program], objects: [w.deed], accounts: [] }, { programs: 'open' })
  open.run('no program', nothing, 'predicate:invalid_program@3', { edit: b => { b.programs = [encode([1n, 2n])] } })
  const box: NewOutput = { ownership: gate, datum: UNIT, redeemer: encode(1n) }
  const other = predicate(UnitTy, U64Ty, (_d, count) => rules([tx.outputs.length().lt(count), 8]))
  const [kept] = open.run('a program and an object under it', { ...good, programs: [other.program],
    outputs: [{ ...box, ownership: guardedBy(other.ref), redeemer: encode(2n) }] })
  open.run('refused by the program that came with it', { signers: [], inputs: [{ object: kept!, redeemer: encode(1n) }], outputs: [to(dave)] }, 'predicate:rejected(8)@5')
  open.run('accepted by it', { signers: [], inputs: [{ object: kept!, redeemer: encode(2n) }], outputs: [to(dave)] })

  // GV-06: Alice's key is withdrawn at a later authority cut
  const cuts = new Scenario('authority cuts', w.genesis), at2 = (b: IntentBody) => { b.authorityCutMs = 2n }
  const [rest] = cuts.run('at the first cut', { ...good, outputs: [{ ...to(alice), successorOf: w.deed }, to(bob)] })
  const spend: IntentPlan = { ...by(alice), inputs: [{ object: rest! }], outputs: [to(bob)] }
  cuts.run('at the second, without her key', spend, 'auth:unknown_principal@2', { edit: at2, binding: { cut: 2n }, keys: [bob.publicKey] })
  cuts.run('at the second, revoked', spend, 'auth:revoked@2', { edit: at2, binding: { cut: 2n, revoked: [alice.principalId] } })
  cuts.run('naming the second at the first', spend, 'auth:authority_cut_mismatch@2', { edit: at2 })
  cuts.run('at the second, with her key', spend, 'accepted', { edit: at2, binding: { cut: 2n } })
  return [s, open, cuts]
}

/** Stages 3 and 4 for capabilities: holding, limits, delegation and revocation. */
function capabilities(): Scenario[] {
  const w = world(), s = new Scenario('capabilities', w.genesis), usd = w.usd.resourceId
  const mintTo = (who: Signer, cap: VersionedObject, ...amounts: bigint[]): IntentPlan => ({ ...by(who), refs: [cap], takes: amounts.map(n => make(w.usd, n, who, { mint: cap })) })
  const exceeded = 'capability:quantitative_exceeded@3', one = mintTo(alice, w.mint, 1n), needless = 'capability:unneeded_use@3'
  s.run('a mint without a capability', { ...one, takes: [make(w.usd, 1n, alice)] }, 'supply:not_allowed@3')
  // As if a capability of this giver's
  const taken = (o: VersionedObject, giver = alice): VersionedObject => ({ ...o, capability: { ...w.mint.capability!, giver: giver.principalId } })
  s.run('a mint by an object that is none', mintTo(alice, taken(w.deed), 1n), 'capability:not_found@3')
  s.run('a mint by a capability of another giver', mintTo(alice, taken(w.mint, bob), 1n), 'capability:not_found@3')
  s.run('a mint by a capability not read', { ...one, refs: [] }, 'capability:not_found@3')
  s.run('a mint by a power to act', mintTo(alice, w.pass, 1n), 'capability:scope_violation@3')
  s.run('a mint of an asset it does not name', { ...one, takes: [make(w.tin, 1n, alice, { mint: w.mint })] }, 'capability:scope_violation@3')
  s.run('by someone who does not hold it', mintTo(bob, w.mint, 1n), 'capability:not_held@3')
  s.run('a use for one mint named twice', one, needless, { edit: b => { b.capabilityUses.push(b.capabilityUses[0]!) } })
  s.run('a use for a payment', { ...one, takes: [...one.takes!, give(alice, w.usd, 1n, bob)] }, needless, { edit: b => { b.capabilityUses[0]!.use = { kind: 'mint', takeIndex: 1 } } })
  s.run('a use for a mint that is not there', one, needless, { edit: b => { b.capabilityUses[0]!.use = { kind: 'mint', takeIndex: 1 } } })
  s.run('made on the word of its issuer, not of the asset', { ...one, takes: [make(w.usd, 1n, alice, { by: alice.principalId })] }, 'row:not_allowed@4')
  s.run('over the limit for one transition', mintTo(alice, w.mint, 61n), exceeded)
  s.run('over it in two parts', mintTo(alice, w.mint, 30n, 31n), exceeded)
  s.run('at the limit', mintTo(alice, w.mint, 60n))
  s.run('over the total', mintTo(alice, w.mint, 41n), exceeded)

  const child = (parent: VersionedObject, holder: Signer, more: Partial<Capability> = {}): NewOutput => ({ ...to(holder), capability: {
    ...parent.capability!, limits: none, delegationDepth: parent.capability!.delegationDepth - 1, lineage: [...parent.capability!.lineage, parent.objectId], ...more } })
  const delegate = (name: string, expected: string, out: NewOutput, who = alice, refs = [w.mint]) => s.run(name, { ...by(who), refs, outputs: [out] }, expected)
  const wide = 'capability:not_attenuated@4'
  delegate('delegated by someone else', 'capability:not_held@4', child(w.mint, bob), bob)
  delegate('delegated without reading the parent', 'capability:not_found@4', child(w.mint, bob), alice, [])
  delegate('as deep as the parent', wide, child(w.mint, bob, { delegationDepth: 2 }))
  delegate('of another kind', wide, child(w.mint, bob, { spec: acting(alice.principalId) }))
  delegate('over another asset', wide, child(w.mint, bob, { spec: { kind: 'MintCap', resourceIds: [w.tin.resourceId] } }))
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
  const revoke = (who: Signer, ...what: VersionedObject[]): IntentPlan => ({ ...by(who), revoke: what })
  s.run('revoked by its holder', revoke(carol, deep), 'capability:revoker_unsigned@3')
  s.run('revoked where there is none', revoke(alice, taken(w.deed)), 'capability:not_found@3')
  s.run('revoked as of another giver', revoke(alice, taken(deep, bob)), 'capability:not_found@3')
  s.run('revoked and used at once', { ...mintTo(carol, deep, 1n), ...by(bob, carol), revoke: [deep] }, 'capability:revoked@3')
  const byBob = s.branch('revoked by its delegator')
  byBob.run('the middle of a line cannot be revoked by its holder alone', revoke(bob, given), 'capability:revoker_unsigned@3')
  byBob.run('revoked', revoke(bob, deep))
  byBob.run('its parent still works', mintTo(bob, given, 1n))
  s.run('revoked from the top', revoke(alice, given))
  s.run('used after', mintTo(bob, given, 1n), 'capability:revoked@3')
  s.run('used below', mintTo(carol, deep, 1n), 'capability:revoked@3')
  s.run('revoked twice', revoke(alice, given), 'capability:revoked@3')
  delegate('delegated after', 'capability:revoked@4', child(given, dave), bob, [given])

  const move = (c: Capability): IntentPlan => ({ ...by(alice), inputs: [{ object: w.mint }], outputs: [{ ...to(bob), successorOf: w.mint, capability: c }] })
  s.run('moved and widened', move({ ...w.mint.capability!, limits: none }), 'capability:successor_mismatch@4')
  s.run('a capability made of a deed', { ...redone(w), outputs: [{ ...to(alice), successorOf: w.deed, capability: w.mint.capability }] }, 'capability:successor_mismatch@4')
  const [moved] = s.run('moved', move(w.mint.capability!))
  s.run('what is left of it, by its new holder', mintTo(bob, moved!, 26n), exceeded)
  s.run('all that is left of it', mintTo(bob, moved!, 25n))

  // Roots, and the uses that name what is done
  const p = new Scenario('acting', w.genesis), scope = acting(alice.principalId, { targetObjectId: w.deed.objectId })
  const grant = (name: string, who: Signer, c: Capability, expected = 'accepted') => p.run(name, { ...by(who), outputs: [{ ...to(bob), capability: c }] }, expected)[0]!
  grant('granted by someone else', bob, capability(alice, scope), 'capability:grantor_unsigned@4')
  grant('a mint of what others defined', alice, capability(alice, { kind: 'MintCap', resourceIds: [usd] }), 'capability:not_issuable@4')
  p.run('granted under another giver', { ...by(alice), outputs: [{ ...to(bob), capability: { ...capability(alice, scope), giver: bob.principalId } }] }, 'capability:malformed@4')
  const silver = descriptor(bob, 'silver', { mintedBy: 'nobody' }), minted = descriptor(bob, 'silver', { mintedBy: 'issuer' }), over = (d: typeof silver): NewOutput => ({ ...to(bob), capability: capability(bob, { kind: 'MintCap', resourceIds: [d.resourceId] }) })
  p.run('a mint of a fixed supply', { ...by(bob), definitions: [silver], outputs: [over(silver)] }, 'capability:not_issuable@4')
  p.run('a mint of a new asset', { ...by(bob), definitions: [minted], outputs: [over(minted)] })
  const cap = grant('granted', alice, capability(alice, scope, { delegationDepth: 1 }))
  const use = (c: VersionedObject, act: NamedUse['act'] = w.deed): NamedUse => ({ capability: c, act, amount: 1n })
  const doing = (c: VersionedObject, uses = [use(c)]): IntentPlan => ({ ...by(alice, bob), inputs: [{ object: w.deed }], refs: [c], uses, outputs: [to(alice)] })
  p.run('used by someone else', { ...doing(cap), ...by(alice, dave) }, 'capability:not_held@3')
  p.run('used on something else', { ...doing(cap, [use(cap, w.lease)]), inputs: [{ object: w.deed }, { object: w.lease }] }, 'capability:scope_violation@3')
  p.run('used for a mint', { ...doing(cap, []), takes: [make(w.usd, 1n, alice, { mint: cap })] }, 'capability:scope_violation@3')
  p.run('a power to mint, used to act', doing(w.mint), 'capability:scope_violation@3')
  const narrower = (c: Partial<Capability>): IntentPlan => ({ ...by(bob), refs: [cap], outputs: [{ ...to(dave), capability: { ...cap.capability!, delegationDepth: 0, lineage: [cap.objectId], ...c } }] })
  p.run('delegated for more objects', narrower({ spec: { ...scope, targetObjectId: null } }), wide)
  p.run('delegated for another grantor', narrower({ spec: { ...scope, grantor: bob.principalId } }), wide)
  p.run('delegated for one agreement', narrower({ spec: { ...scope, boundDigest: fixed(3) } }))
  const timed = (more: Partial<Capability>, name: string) => grant(name, alice, capability(alice, scope, more))
  const bound = { validFromMs: null, expiresAtMs: null, expiresAtAuthorityCutMs: null }, expired = 'capability:expired@3'
  p.run('not valid yet', doing(timed({ temporalBound: { ...bound, validFromMs: 5000n } }, 'for later')), expired)
  p.run('no longer valid', doing(timed({ temporalBound: { ...bound, expiresAtMs: 1000n } }, 'for before')), expired)
  const earlier = timed({ temporalBound: { ...bound, expiresAtAuthorityCutMs: 0n } }, 'for an earlier authority'), later = p.branch('under a later authority')
  later.run('past its authority cut', doing(earlier), expired, { edit: b => { b.authorityCutMs = 1n }, binding: { cut: 1n } })
  p.run('before the authority it asks for', doing(timed({ minAuthorityCutMs: 2n }, 'for a later authority')), 'capability:stale_authority@3')
  const bounded = timed({ temporalBound: { ...bound, expiresAtMs: 5000n }, delegationDepth: 1 }, 'for a while')
  p.run('delegated for longer', { ...by(bob), refs: [bounded], outputs: [child(bounded, dave, { temporalBound: bound })] }, wide)
  p.run('used as allowed', doing(cap))

  // A limit per period: later periods close earlier ones
  const token = descriptor(bob, 'token')
  const t = new Scenario('periods', { resources: [token], objects: [genesisObject('monthly', { ownership: owned(bob), capability: capability(bob,
    { kind: 'MintCap', resourceIds: [token.resourceId] }, { limits: { total: 250n, perTx: null, period: { lengthMs: 1000n, amount: 100n } } }) })] })
  const monthly = t.genesis.objects![0]!, issue = (n: bigint): IntentPlan => ({ ...by(bob), refs: [monthly], takes: [make(token, n, bob, { mint: monthly })] })
  t.run('all of a period', issue(100n), 'accepted', { time: 1998n })
  t.run('more in it', issue(1n), exceeded, { time: 1999n })
  t.run('the next period', issue(100n), 'accepted', { time: 2000n })
  t.run('dated back into the one before', issue(1n), 'capability:period_closed@3', { time: 1999n })
  t.run('over the total in a later one', issue(51n), exceeded, { time: 9000n })
  t.run('the rest of the total', issue(50n), 'accepted', { time: 9000n })
  return [s, byBob, p, later, t]
}

/** What there is of an asset, and what makes and destroys it. */
function supplies(): Scenario[] {
  const w = world(), s = new Scenario('supplies', w.genesis), mint = { mint: w.mint }, little = 'row:too_little@4', kind = 'supply:wrong_kind@3'
  const making = (...takes: Taking[]): IntentPlan => ({ ...by(alice), refs: [w.mint], takes }), alices = (...takes: Taking[]): IntentPlan => ({ ...by(alice), takes })
  s.run('over the cap', making(make(w.capped, 51n, alice, mint)), 'supply:too_large@4')
  s.run('over it in two parts', making(make(w.capped, 50n, alice, mint), make(w.capped, 1n, bob, mint)), 'supply:too_large@4')
  s.run('at the cap', making(make(w.capped, 50n, alice, mint)))
  s.run('and one', making(make(w.capped, 1n, alice, mint)), 'supply:too_large@4')
  s.run('ten destroyed, which makes room', alices(destroy(alice, w.capped, 10n)))
  s.run('and ten made', making(make(w.capped, 10n, bob, mint)))
  s.run('an amount of what has units', making(make(w.art, 2n, alice, mint)), kind)
  s.run('a unit of what has amounts', making(makeUnit(w.usd, 1, alice, mint)), kind)
  s.run('destroyed as an amount, and has units', alices(give(alice, unit(w.art, 1), 1n, { supply: w.art.resourceId })), kind)
  s.run('destroyed as something else', alices(give(alice, w.usd, 1n, { supply: w.gold.resourceId })), 'supply:wrong_asset@3')
  s.run('a unit destroyed as another', alices(give(alice, unit(w.art, 1), 1n, { supply: w.art.resourceId, unit: unitId(2) })), 'supply:wrong_asset@3')
  s.run('made of what nobody defined', alices(make({ resourceId: fixed(9) }, 1n, alice)), 'supply:unknown_resource@3')
  s.run('destroyed of what nobody defined', alices(give(alice, w.usd, 1n, { supply: fixed(9) })), 'supply:unknown_resource@3')
  s.run('made of a fixed supply', { ...by(bob), takes: [make(w.gold, 1n, bob)] }, 'supply:fixed@3')
  s.run('destroyed of one', { ...by(bob), takes: [destroy(bob, w.gold, 1n)] })
  s.run('a unit that exists', making(makeUnit(w.art, 1, alice, mint)), little)
  s.run('a unit twice', making(makeUnit(w.art, 3, alice, mint), makeUnit(w.art, 3, bob, mint)), little)
  s.run('two of a unit', making({ ...makeUnit(w.art, 3, alice, mint), amount: 2n }), little)
  s.run('a new unit', making(makeUnit(w.art, 3, alice, mint)))
  s.run('a unit given away', alices(give(alice, unit(w.art, 2), 1n, bob)))
  s.run('and once more', alices(give(alice, unit(w.art, 2), 1n, carol)), little)
  s.run('a unit that is another\'s, destroyed', alices(destroyUnit(alice, w.art, 2)), little)
  s.run('destroyed', alices(destroyUnit(alice, w.art, 3)))
  s.run('a unit that was destroyed', making(makeUnit(w.art, 3, alice, mint)), little)
  s.run('more destroyed than she has', alices(destroy(alice, w.usd, 101n)), little)
  s.run('what is another\'s, destroyed', alices(destroy(carol, w.usd, 1n)), 'row:not_signed@3')
  s.run('destroyed and made at once', making(destroy(alice, w.usd, 40n), make(w.usd, 10n, bob, mint)))
  s.run('what is made, spent before it is there', making(make(w.usd, 10n, alice, mint), give(alice, w.usd, 61n, bob)), little)
  const press = genesisObject('press', { ownership: owned(alice), capability: capability(alice, { kind: 'MintCap', resourceIds: [w.usd.resourceId] }) })
  const all = new Scenario('as much as there can be', { resources: [w.usd], objects: [press], accounts: [has(alice, w.usd, 100n)] })
  const print = (n: bigint, who = alice): IntentPlan => ({ ...by(alice), refs: [press], takes: [make(w.usd, n, who, { mint: press })] })
  all.run('one more than any number', print(MOST + 1n), 'row:malformed@1')
  all.run('one too many with what there is', print(MOST - 99n), little)
  all.run('all there can be', print(MOST - 100n))
  all.run('and one', print(1n, bob), little)
  all.run('half of it destroyed', alices(destroy(alice, w.usd, 1n << 127n)))
  all.run('and made again', print(1n << 127n, bob))
  all.run('and one more', print(1n, bob), little)
  return [s, all]
}

/** Accounts: who pays out of one, and what is left. */
function accounts(): Scenario[] {
  const w = world(), s = new Scenario('accounts', w.genesis), unsigned = 'row:not_signed@3', little = 'row:too_little@4'
  const send = (n: bigint, from = alice, who = bob): IntentPlan => ({ ...by(from), takes: [give(from, w.usd, n, who)] })
  s.run('that nobody signs', { ...send(10n), ...by(bob) }, unsigned)
  s.run('on the word of who signs, from another\'s', { ...by(bob), takes: [give(alice, w.usd, 10n, bob, { by: bob.principalId })] }, 'row:not_allowed@4')
  s.run('one of two owners signs', { ...by(alice), takes: [give(alice, w.usd, 9n, bob), give(carol, w.usd, 1n, bob)] }, unsigned)
  s.run('what nobody defined', { ...by(alice), takes: [give(alice, { resourceId: fixed(9) }, 10n, bob)] }, little)
  s.run('a collection as an amount', { ...by(alice), takes: [give(alice, w.art, 1n, bob)] }, little)
  s.run('more than there is', send(101n), little)
  s.run('more than there is, in two parts', { ...by(alice), takes: [give(alice, w.usd, 60n, bob), give(alice, w.usd, 41n, carol)] }, little)
  s.run('from an account that never was', send(1n, dave), little)
  s.run('spending what it pays in', { ...by(alice, carol), takes: [give(carol, w.usd, 20n, alice), give(alice, w.usd, 110n, bob)] }, little)
  s.run('and in the other order', { ...by(alice, carol), takes: [give(alice, w.usd, 110n, bob), give(carol, w.usd, 20n, alice)] }, little)

  const first = { ...send(30n), once: { id: onceId(null, new Uint8Array(28)) } }
  s.run('a payment', first)
  s.run('the same again', first, 'once:done@1')
  s.run('another under its id', { ...send(31n), once: first.once }, 'once:done@1')
  s.run('two payments to one account', { ...by(alice), takes: [give(alice, w.usd, 4n, bob), give(alice, w.usd, 6n, bob)] })
  s.run('out and back in', { ...by(alice), takes: [give(alice, w.usd, 60n, alice)] })
  s.run('all of it, and no row left', send(60n))
  s.run('one more', send(1n), little)
  s.run('two owners trade', { ...by(bob, carol), takes: [give(bob, w.gold, 7n, carol), give(carol, w.usd, 20n, bob)] })
  s.run('a piece of art for money', { ...by(alice, bob), takes: [give(alice, unit(w.art, 1), 1n, bob), give(bob, w.usd, 25n, alice)] })
  s.run('made into an account', { ...by(alice), refs: [w.mint], takes: [make(w.usd, 5n, carol, { mint: w.mint })] })
  s.run('destroyed from one', { ...by(alice), takes: [destroy(alice, w.usd, 25n)] })
  s.run('its own first supply', { ...by(dave), definitions: [descriptor(dave, 'points')], takes: [make(descriptor(dave, 'points'), 3n, dave)] })

  // Rights to spend: a contract lets others pay out of its account, within limits the kernel counts
  const chest = genesisObject('chest', { ...treasuryOf({ members: [{ who: alice.principalId, weight: 1n }], threshold: 1n }), datum: treasuryOf({ members: [{ who: alice.principalId, weight: 1n }], threshold: 1n }).datum! })
  const m = new Scenario('allowances', { ...w.genesis, programs: [...w.genesis.programs, treasury], objects: [...w.genesis.objects, chest],
    accounts: [...w.genesis.accounts, has(accountOf(chest), w.usd, 100n), has(accountOf(chest), w.gold, 50n)] })
  const exceeded = 'capability:quantitative_exceeded@3', from = asTreasury(chest, [alice.principalId]), no = 'predicate:rejected(1302)@5'
  const cap = m.run('granted', allow({ from, to: bob.principalId, resourceId: w.usd.resourceId, recipient: carol.principalId, delegationDepth: 1, limits: { total: 60n, perTx: 40n, period: { lengthMs: 1000n, amount: 45n } } }))[0]!
  const draw = (c: VersionedObject, amount: bigint, who = bob, to = carol, of: Asset = w.usd): IntentPlan => payment({ from: { ...from, signers: [] }, to: to.principalId, resourceId: of.resourceId, amount, allowance: { capability: c, by: who.principalId } })
  m.run('without using it', { ...draw(cap, 5n), uses: [] }, no)
  m.run('used for less than is paid', { ...draw(cap, 5n), uses: [{ capability: cap, act: { take: 0 }, amount: 4n }] }, no)
  m.run('to someone it does not allow', draw(cap, 5n, bob, bob), no)
  m.run('of an asset it is not for', draw(cap, 5n, bob, carol, w.gold), no)
  m.run('with terms put on it', { ...draw(cap, 5n), takes: draw(cap, 5n).takes!.map(t => ({ ...t, laid: { terms: { by: null, of: w.usd.resourceId, least: 0n, per: null, only: null, from: 0n, until: forDays(1), bound: true }, form: null } })) }, no)
  m.run('by someone who does not hold it', draw(cap, 5n, dave), 'capability:not_held@3')
  m.run('over what one transition may take', draw(cap, 41n), exceeded)
  m.run('as much as one may', draw(cap, 40n))
  m.run('over the period', draw(cap, 6n), exceeded)
  const twice: IntentPlan = { ...draw(cap, 3n), takes: [...draw(cap, 3n).takes!, ...draw(cap, 3n).takes!], uses: [0, 1].map(take => ({ capability: cap, act: { take }, amount: 3n })) }
  m.run('two payments over it together', twice, exceeded)
  m.now = 5000n
  const [child] = m.run('passed on', passOn(cap, bob.principalId, dave.principalId)) as [VersionedObject]
  m.run('over the total', draw(cap, 21n), exceeded)
  m.run('over it by the child', draw(child, 21n, dave), exceeded)
  m.run('by the child', draw(child, 14n, dave))
  m.run('two payments, the rest of the total', twice)
  m.run('one more by the child', draw(child, 1n, dave), exceeded)
  const wide = m.run('without limits', allow({ from, to: bob.principalId, resourceId: w.usd.resourceId }))[0]!
  m.run('more than the account has', draw(wide, 41n), little)
  m.run('all it has, to anybody', draw(wide, 40n, bob, bob))
  m.run('revoked', revoking(from, wide))
  m.run('after that', draw(wide, 1n), 'capability:revoked@3')

  // Accounts of guarded objects: who pays in needs nothing of the object, and its predicate judges each take, the object only read
  const pot = genesisObject('pot', { ownership: guardedBy(halving.ref), datum: encode(w.usd.resourceId) }), its = accountOf(pot), theirs = accountOf(w.locked)
  const o = new Scenario('accounts of objects', { ...w.genesis, programs: [...w.genesis.programs, halving.program], objects: [...w.genesis.objects, pot],
    accounts: [...w.genesis.accounts, has(accountOf(w.deed), w.usd, 9n)] })
  const top = (n: bigint): IntentPlan => ({ ...by(alice), takes: [give(alice, w.usd, n, its)] }), judged = { redeemer: UNIT }
  const half = (n: bigint, more: Partial<IntentPlan> = {}): IntentPlan => ({ ...by(dave), refs: [pot], takes: [give(its, w.usd, n, dave, judged)], ...more })
  o.run('paid into', top(40n))
  o.run('paid into again, the object as it was', top(20n))
  o.run('taken without the object', half(30n, { refs: [], takes: [give(its, w.usd, 30n, dave)] }), unsigned)
  o.run('taken beside another object', half(5n, { refs: [], takes: [give(its, w.usd, 5n, dave)], inputs: [{ object: w.locked, redeemer: encode(0n) }] }), unsigned)
  o.run('taken under the object\'s own id', half(30n, { takes: [give(pot.objectId, w.usd, 30n, dave, judged)] }), unsigned)
  o.run('without a redeemer', half(30n, { takes: [give(its, w.usd, 30n, dave)] }), 'predicate:missing_redeemer@5')
  o.run('more than half', half(31n), 'predicate:rejected(21)@5')
  o.run('more than there is', half(61n), little)
  o.run('and some paid back in', half(30n, { takes: [give(its, w.usd, 29n, dave, judged), give(its, w.usd, 1n, its, judged)] }), 'predicate:rejected(23)@5')
  o.run('beside someone else\'s', half(30n, { ...by(alice), takes: [give(its, w.usd, 30n, dave, judged), give(alice, w.usd, 1n, dave)] }), 'predicate:rejected(22)@5')
  o.run('half of it, to two accounts', half(30n, { takes: [give(its, w.usd, 10n, dave, judged), give(its, w.usd, 20n, carol, judged)] }))
  o.run('half of the rest, the object as it was', half(15n))
  o.run('consumed, which its terms do not allow', { ...by(dave), inputs: [{ object: pot, redeemer: UNIT }], outputs: [to(dave)] }, 'predicate:rejected(20)@5')
  // A principal's own object has no accounts: its owner owns them
  o.run('from the account of an object a person owns', { ...by(alice), inputs: [{ object: w.deed }], takes: [give(accountOf(w.deed), w.usd, 9n, alice)] }, unsigned)
  const opened = (consumed: bigint, usd: bigint, gold: bigint): IntentPlan => ({ signers: [], inputs: [{ object: w.locked, redeemer: encode(consumed) }], outputs: [to(carol)],
    takes: [give(theirs, w.usd, 9n, carol, { redeemer: encode(usd) }), give(theirs, w.gold, 4n, carol, { redeemer: encode(gold) })] })
  o.run('its consumption refused', opened(2n, 1n, 1n), 'predicate:rejected(7)@5')
  o.run('one of two takes refused', opened(1n, 1n, 2n), 'predicate:rejected(7)@5')
  o.run('the other refused', opened(1n, 2n, 1n), 'predicate:rejected(7)@5')
  const [enter] = o.run('leave to act for Alice on it', { ...by(alice), outputs: [{ ...to(bob), capability: capability(alice, acting(alice.principalId, { targetObjectId: w.locked.objectId })) }] }) as [VersionedObject]
  const does = (take: number, plan: IntentPlan): IntentPlan => ({ ...plan, ...by(bob), refs: [...plan.refs ?? [], enter], uses: [{ capability: enter, act: { take }, amount: 1n }] })
  o.run('acting on a take from another object', does(0, half(5n)), 'capability:scope_violation@3')
  o.run('acting on a take of a person', does(0, { takes: [give(bob, w.gold, 1n, dave)], signers: [] }), 'intent:malformed_inputs@3')
  o.run('what the object and its accounts hold, acting on one', does(0, opened(1n, 1n, 1n)))
  o.run('paid in after the object ended', { ...by(alice), takes: [give(alice, w.usd, 1n, theirs)] })
  o.run('and gone for good', { ...by(dave), refs: [w.locked], takes: [give(theirs, w.usd, 1n, dave, { redeemer: encode(0n) })] }, 'object:not_found@3')
  return [s, m, o]
}

/**
 * Powers to act for a guarded object: its predicate is asked about each grant and each revocation, also when the object is
 * consumed, and taking part in the object's transition for something else gives nobody one.
 */
function grantsByObjects(): Scenario[] {
  const w = world(), pot = genesisObject('pot', { ownership: guardedBy(halving.ref), datum: encode(w.usd.resourceId) }), theirs = accountOf(w.locked)
  const s = new Scenario('granted by objects', { ...w.genesis, programs: [...w.genesis.programs, halving.program], objects: [...w.genesis.objects, pot], accounts: [...w.genesis.accounts, has(accountOf(pot), w.usd, 90n)] })
  const over = (o: { objectId: Uint8Array }, more: Partial<Capability> = {}) => capability({ principalId: accountOf(o) }, acting(accountOf(o)), { delegationDepth: 1, limits: { total: 7n, perTx: null, period: null }, ...more })
  const yes = (n: bigint) => ({ redeemer: encode(n) }), unsigned = 'capability:grantor_unsigned@4', missing = 'predicate:missing_redeemer@5', no = 'predicate:rejected(7)@5'
  /** Dave, a stranger to every object, gives himself something. */
  const grant = (c: Capability, more: Partial<IntentPlan> = {}, grantedWith?: { redeemer: Uint8Array }): IntentPlan =>
    ({ ...by(dave), outputs: [{ ...to(dave), capability: c, ...(grantedWith ? { grant: grantedWith } : {}) }], ...more })
  s.run('without the object', grant(over(w.locked)), unsigned)
  s.run('beside another object', grant(over(w.locked), { refs: [pot] }), unsigned)
  s.run('under the object\'s own id', grant(capability({ principalId: w.locked.objectId }, acting(w.locked.objectId)), { refs: [w.locked] }), unsigned)
  s.run('over an object a person owns', grant(over(w.deed), { ...by(alice), refs: [w.deed] }), unsigned)
  s.run('the object read, its predicate not asked', grant(over(w.locked), { refs: [w.locked] }), missing)
  s.run('its predicate refuses', grant(over(w.locked), { refs: [w.locked] }, yes(2n)), no)
  s.run('a predicate that knows nothing of grants', grant(over(pot), { refs: [pot] }, { redeemer: UNIT }), 'predicate:rejected(20)@5')
  // Closing the object, or taking from its accounts as its terms allow, says nothing about a power to act for it
  const [mine] = grant(over(w.locked)).outputs!, [his] = grant(over(pot)).outputs!
  const closing = (grantedWith?: { redeemer: Uint8Array }): IntentPlan => ({ ...by(dave), inputs: [{ object: w.locked, ...yes(2n) }], outputs: [to(dave), { ...mine!, ...(grantedWith ? { grant: grantedWith } : {}) }] })
  s.run('slipped into its end', closing(), missing)
  s.run('slipped into its end, and refused', closing(yes(1n)), no)
  const halved = (grantedWith?: { redeemer: Uint8Array }): IntentPlan => ({ ...by(dave), refs: [pot], takes: [give(accountOf(pot), w.usd, 5n, dave, { redeemer: UNIT })], outputs: [{ ...his!, ...(grantedWith ? { grant: grantedWith } : {}) }] })
  s.run('slipped into a payout', halved(), missing)
  s.run('slipped into a payout, and refused', halved({ redeemer: UNIT }), 'predicate:rejected(20)@5')
  s.run('a redeemer for a grant that is none', { ...grant(over(w.locked), { refs: [w.locked] }, yes(1n)), outputs: [{ ...to(dave), grant: yes(1n) }] }, 'predicate:unexpected_redeemer@5')
  // Neither is a thing done to an object, so nobody acts on one, nor uses another ledger's state for one
  const [enter] = s.run('leave to act for Alice', { ...by(alice), outputs: [{ ...to(dave), capability: capability(alice, acting(alice.principalId)) }] }) as [VersionedObject]
  for (const kind of ['grant', 'revocation'] as const) s.run('acting on a ' + kind, { ...grant(over(w.locked), { refs: [w.locked, enter], uses: [{ capability: enter, act: w.deed, amount: 1n }], inputs: [{ object: w.deed }], ...by(alice, dave) }, yes(1n)) },
    'intent:malformed_inputs@3', { edit: b => { const { use } = b.capabilityUses[0]!; if (use.kind === 'act') use.target = { kind, index: 0 } } })

  const ended = s.branch('ended')
  ended.run('its end, and the power it grants', closing(yes(2n)))
  const [purse, agent] = s.run('granted, the object only read', grant(over(w.locked), { refs: [w.locked], outputs: [{ ...mine!, grant: yes(2n) },
    { ...to(bob), capability: capability({ principalId: theirs }, acting(theirs)), grant: yes(2n) }] })) as [VersionedObject, VersionedObject]
  const draw = (cap: VersionedObject, n: bigint, who: Signer): IntentPlan => ({ ...by(who), refs: [w.locked, cap], takes: [give(theirs, w.usd, n, who, yes(0n))], uses: [{ capability: cap, act: { take: 0 }, amount: n }] })
  s.run('used, the object left alone', draw(purse, 2n, dave))
  s.run('used beyond its limit', draw(purse, 6n, dave), 'capability:quantitative_exceeded@3')
  const [handed] = s.run('handed on', { ...by(dave), refs: [purse], outputs: [{ ...to(carol), capability: over(w.locked, { lineage: [purse.objectId], delegationDepth: 0 }) }] }) as [VersionedObject]
  const revoke = (cap: VersionedObject, who: Signer, asked?: { redeemer: Uint8Array }, more: Partial<IntentPlan> = {}): IntentPlan =>
    ({ ...by(who), refs: [w.locked], revoke: [{ ...cap, ...asked }], ...more }), nobody = 'capability:revoker_unsigned@3'
  s.run('revoked by a stranger', revoke(purse, bob, undefined, { refs: [] }), nobody)
  s.run('revoked by its holder', revoke(purse, dave, undefined, { refs: [] }), nobody)
  s.run('revoked beside another object', revoke(purse, bob, undefined, { refs: [pot] }), nobody)
  s.run('revoked, the predicate not asked', revoke(purse, bob), missing)
  s.run('revoked, and refused', revoke(purse, bob, yes(1n)), no)
  s.run('another\'s power revoked in its name', { ...revoke(enter, bob, yes(0n)) }, nobody)
  const one = s.branch('handed on, and taken back')
  one.run('by who handed it on, the object not asked', revoke(handed, dave))
  one.run('used after', draw(handed, 1n, carol), 'capability:revoked@3')
  one.run('the one above it still works', draw(purse, 1n, dave))
  s.run('one handed on is revoked by the object above', revoke(handed, bob, yes(0n)))
  s.run('all of it revoked', { ...revoke(purse, bob, yes(0n)), revoke: [{ ...purse, ...yes(0n) }, { ...agent, ...yes(0n) }] })
  s.run('used after', draw(purse, 1n, dave), 'capability:revoked@3')

  // An object that holds a capability hands it on under the principal of its accounts, and takes it back by its predicate
  const chest = genesisObject('chest', { ownership: gate, datum: UNIT, capability: capability(alice, acting(alice.principalId), { delegationDepth: 1 }) })
  const h = new Scenario('handed on by an object', { ...w.genesis, objects: [...w.genesis.objects, chest] })
  const [kept, lent] = h.run('handed on, the object going on', { ...by(dave), inputs: [{ object: chest, ...yes(2n) }], outputs: [
    { ownership: gate, datum: UNIT, capability: chest.capability, successorOf: chest, ...yes(2n) }, { ...to(dave), capability: { ...chest.capability!, delegationDepth: 0, lineage: [chest.objectId] } }] }) as [VersionedObject, VersionedObject]
  const back = (more: { redeemer?: Uint8Array }, refs = [kept]): IntentPlan => ({ ...by(bob), refs, revoke: [{ ...lent, ...more }] })
  h.run('taken back by a stranger', back({}, []), nobody)
  h.run('taken back, the predicate not asked', back({}), missing)
  h.run('taken back', back(yes(0n)))
  return [s, ended, one, h]
}

/** A supply its definition fixes, though the ledger holds a capability to mint it: no transition and no `genesisState` leaves both. */
function forged(): Scenario[] {
  const w = world(), open = { ...w.gold, mintedBy: 'issuer' as const }
  const press = genesisObject('press', { ownership: owned(bob), capability: capability(bob, { kind: 'MintCap', resourceIds: [w.gold.resourceId] }) })
  // No ledger comes to this, since an asset's id is made from all of its definition. The rule stands by itself
  const s = new Scenario('a fixed supply with a mint', { resources: [open], objects: [press] }, {}, [[`asset/${toHex(w.gold.resourceId)}`, 'definitions', new Uint8Array(), encodeLedgerCbor(encodeResourceDescriptor(w.gold))]])
  s.run('minted', { ...by(bob), refs: [press], takes: [make(w.gold, 1n, bob, { mint: press })] }, 'supply:fixed@3')
  return [s]
}

/** A datum written by hand, as the only output of a transition of Alice's. */
const datum = (hex: string): [IntentPlan, StepOptions] => [nothing, { edit: b => { b.proposedOutputs[0]!.datum = fromHex(hex) } }]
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
    const [plan, options] = datum(hex)
    s.run(name, plan, code, options)
  }
  const start = new Scenario('a byte order mark', w.genesis), [plan, options] = datum('64efbbbf61')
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
      { edit: b => { b.takes[0]!.redeemer = { value: fill(n), fuelLimit: 0n } } }))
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
    ({ signers: [], inputs: [{ object: w.locked, redeemer: encode(count) }], outputs: [to(dave)], ...more }), theirs = accountOf(w.locked)
  s.run('no redeemer', open(1n), 'predicate:missing_redeemer@5', { edit: b => { b.consumedInputs[0]!.redeemer = null } })
  const idle = { value: UNIT, fuelLimit: 0n }, unasked = (name: string, plan: IntentPlan, edit: (b: IntentBody) => void) => s.run('a redeemer for ' + name, plan, 'predicate:unexpected_redeemer@5', { edit })
  unasked('an output that somebody owns', open(1n), b => { b.proposedOutputs[0]!.redeemer = idle })
  unasked('a capability that nobody grants in a contract\'s name', open(1n), b => { b.proposedOutputs[0]!.grant = idle })
  unasked('an input that somebody owns', redone(w), b => { b.consumedInputs[0]!.redeemer = idle })
  unasked('a take that somebody signs', pay(w, 100n), b => { b.takes[0]!.redeemer = idle })
  unasked('a supply where none is made', pay(w, 100n), b => { b.takes[0]!.supply = idle })
  unasked('a revocation that somebody signs', { ...nothing, revoke: [w.mint] }, b => { b.revocations[0]!.redeemer = idle })
  s.run('a redeemer of another type', open(1n, { inputs: [{ object: w.locked, redeemer: UNIT }] }), 'predicate:bad_redeemer@5')
  s.run('a datum of another type', { ...nothing, outputs: [{ ownership: gate, datum: encode(1n), redeemer: encode(1n) }] }, 'predicate:bad_datum@5')
  s.run('no fuel', open(1n, { inputs: [{ object: w.locked, redeemer: encode(1n), fuel: 0n }] }), 'predicate:fuel_exhausted@5')
  s.run('a step\'s fuel', open(1n, { inputs: [{ object: w.locked, redeemer: encode(1n), fuel: 1n }] }), 'predicate:fuel_exhausted@5')
  s.run('refused', open(2n), 'predicate:rejected(7)@5')
  s.run('the second refused after the first', { ...open(1n), outputs: [{ ownership: gate, datum: UNIT, redeemer: encode(3n) }] }, 'predicate:rejected(7)@5')
  const issue = (count: bigint): IntentPlan => ({ ...by(alice), refs: [w.mint], guards: policyOf(w.governed), takes: [make(w.governed, 3n, alice, { mint: w.mint, policy: { redeemer: encode(count) } })] })
  s.run('a mint its policy refuses', issue(1n), 'predicate:rejected(7)@5')
  s.run('a mint its policy allows', issue(0n))
  s.run('its policy is asked when some is destroyed', { ...by(alice), guards: policyOf(w.governed), takes: [destroy(alice, w.governed, 1n)] }, 'predicate:missing_redeemer@5')
  s.run('and allows it', { ...by(alice), guards: policyOf(w.governed), takes: [destroy(alice, w.governed, 1n, { policy: { redeemer: encode(0n) } })] })
  const said = { redeemer: encode(2n) }
  const [again] = s.run('from one contract to another, with a payout', open(2n, { outputs: [{ ownership: gate, datum: UNIT, ...said }, { ownership: gate, datum: UNIT, ...said }],
    takes: [give(theirs, w.usd, 5n, { output: 0 }, said), give(theirs, w.usd, 3n, dave, said), give(theirs, w.usd, 1n, { output: 1 }, said)] }))
  s.run('kept under its id', { signers: [], inputs: [{ object: again!, redeemer: encode(1n) }], outputs: [{ ownership: gate, datum: UNIT, redeemer: encode(1n), successorOf: again! }] })
  s.run('with what it was given', { ...by(dave), refs: [{ ...again!, version: 1n }], takes: [give(accountOf(again!), w.usd, 5n, dave, { redeemer: encode(0n) })] })

  // 17 references whose datums alone are more than a predicate may be shown
  const books = times(17, i => genesisObject('book ' + i, { ownership: { kind: 'nobody' }, datum: encode('x'.repeat(4000)) }))
  const full = new Scenario('a context too large', { ...w.genesis, objects: [w.locked, ...books] })
  full.run('all of them read', open(1n, { refs: books }), 'bounds:exceeded@5')
  full.run('ten of them read', open(1n, { refs: books.slice(0, 10) }))
  return [s, full]
}

/** A supply under `predicate-controlled`: no capability, and the policy predicate judges whenever some is made or destroyed. */
function decided(): Scenario[] {
  const w = world(), points = descriptor(alice, 'points', { mintedBy: 'program', program: counting.ref })
  const mint = genesisObject('points mint', { ownership: owned(bob), capability: capability(bob, { kind: 'MintCap', resourceIds: [points.resourceId] },
    { limits: { total: 5n, perTx: null, period: null } }) })
  const s = new Scenario('a supply its predicate decides', { ...w.genesis, resources: [...w.genesis.resources, points], objects: [...w.genesis.objects, mint] })
  const said = (count: bigint) => ({ policy: { redeemer: encode(count) } }), refused = 'predicate:rejected(7)@5'
  const change = (...takes: Taking[]): IntentPlan => ({ ...by(dave), guards: policyOf(points), takes })
  s.run('made, and it refuses', change(make(points, 9n, dave, said(1n))), refused)
  s.run('made without its answer', change(make(points, 9n, dave)), 'predicate:missing_redeemer@5')
  s.run('made by anyone', change(make(points, 9n, dave, said(0n))))
  s.run('made twice, the second refused', change(make(points, 1n, dave, said(0n)), make(points, 2n, dave, said(1n))), refused)
  s.run('destroyed, and it refuses', change(destroy(dave, points, 4n, said(1n))), refused)
  s.run('destroyed', change(destroy(dave, points, 4n, said(0n))))
  s.run('another\'s destroyed', { ...change(destroy(dave, points, 5n, said(0n))), ...by(carol) }, 'row:not_signed@3')
  s.run('all that is left destroyed', change(destroy(dave, points, 5n, said(0n))))
  // A capability may still be named, and binds; the predicate decides all the same
  const named = (amount: bigint, count: bigint): IntentPlan => ({ ...change(make(points, amount, bob, { mint, ...said(count) })), ...by(bob), refs: [mint] })
  s.run('under a capability, refused', named(3n, 1n), refused)
  s.run('over a capability', named(6n, 0n), 'capability:quantitative_exceeded@3')
  s.run('under a capability', named(3n, 0n))
  // A policy predicate alone does not lift the need for a capability
  s.run('a governed mint without its capability', { ...by(alice), guards: policyOf(w.governed), takes: [make(w.governed, 3n, alice, said(0n))] }, 'supply:not_allowed@3')
  const own = descriptor(carol, 'own', { mintedBy: 'program', program: counting.ref })
  const start = (count: bigint): IntentPlan => ({ ...by(carol), definitions: [own], guards: policyOf(own), takes: [make(own, 7n, carol, said(count))] })
  s.run('a first supply it refuses', start(1n), refused)
  s.run('a first supply', start(0n))
  return [s]
}

const [warden, clerk, teller, porter, miller, hand, boy] = [11, 12, 13, 14, 15, 16, 17].map(fixtureSigner) as [Signer, Signer, Signer, Signer, Signer, Signer, Signer]
/** Two ledgers to import from: four members of one weight, and one of two thirds beside two of a sixth. */
const vault = new SourceLedger(fixed(6), 'vault', [[warden, 1n], [clerk, 1n], [teller, 1n], [porter, 1n]])
const mill = new SourceLedger(fixed(7), 'mill', [[miller, 4n], [hand, 1n], [boy, 1n]])

/**
 * An asset made against value kept under this very predicate on the vault's ledger. The redeemer
 * says which import: a mint makes exactly what that object says it keeps. Destroying is free.
 */
export const wrapping = predicate(UnitTy, U64Ty, (_datum, index) => rules(
  [tx.target.cases({ Supply: i => tx.takes.at(i).has(t => t.get('to').cases({ Supply: () => yes }, tx.imports.at(index).has(x => and(
    x.get('committee').eq(id(vault.source.committeeConfigHash)), x.get('sourceLogId').eq(id(vault.logId)), x.get('sourceDomainIdHash').eq(id(sha256(utf8(vault.domainId)))),
    x.get('throughMs').le(tx.now), x.get('row').cases({ Object: o => and(not(o.get('hasCapability')), o.get('ownership').cases({ Program: p => p.eq(tx.self) }, no),
      o.get('datumBytes').decode(U64Ty).has(n => n.wide().eq(t.get('amount')))) }, no)))) ) }, no), 9]))
/**
 * A desk that lets its account go, or itself change, on what it is shown: something that keeps an
 * amount, an account of the asset its datum names with at least what is taken out, or that nobody used
 * that very name. It believes the ledgers the log's authority configured, and only what is shown to it.
 */
export const showing = predicate(Bytes32Ty, U64Ty, (resource, index) => rules([tx.target.cases({ Output: () => yes }, tx.imports.at(index).has(x => and(x.get('configured'), x.get('target').eq(tx.target), x.get('row').cases({
  Object: o => o.get('datumBytes').decode(U64Ty).has(() => yes),
  Account: a => and(a.get('resourceId').eq(resource), tx.accounts.every(t => t.get('takenOut').le(a.get('balance')))),
  Unused: u => u.get('actor').eq(resource) })))), 10]))
const wrapped = descriptor(alice, 'wrapped', { mintedBy: 'program', program: wrapping.ref })

const silver = vault.descriptor(warden, 'silver'), kept: Ownership = { kind: 'program', programId: wrapping.ref }
const keptBox = (name: string, amount: bigint) => vault.object(name, { ownership: kept, datum: encode(amount) })
const box40 = keptBox('box', 40n), box25 = keptBox('another box', 25n), sack = vault.object('sack', { ownership: owned(alice), datum: encode(40n) })
const pass = vault.object('pass', { ownership: owned(alice), capability: capability(bob, acting(bob.principalId, { scope: 'enter' })) })
const flour = mill.object('flour', { ownership: { kind: 'nobody' }, datum: encode({ says: 'ground' }) }), wheat = mill.object('wheat', { ownership: owned(bob), datum: encode([1n, 2n]) })
const banked: Start = { programs: [wrapping.program], resources: [silver], accounts: [has(clerk, silver, 7n)] }
/** That nobody used `name` for whoever is called as silver is, which is all the desk below asks. */
const unusedName = (n: number): ImportedRow => ({ kind: 'unused', actor: silver.resourceId, importId: fixed(n) })
/** An object of the mill larger than the rules of any ledger let one be, which its committee signs all the same. */
const outsized = mill.object('with a datum of 4,097 bytes', { ownership: owned(alice), datum: encode(new Uint8Array(4094)) })
/** The vault at 100 and, with a box more and another gone, at 900; the mill at 500; and one who calls itself the vault. */
const [early, later, milled, posing] = [
  vault.state({ ...banked, objects: [box40, sack, pass] }, 100n, { used: [unusedName(61)], unused: [unusedName(60), unusedName(62)] }),
  vault.state({ ...banked, objects: [box40, box25, pass] }, 900n, { unused: [unusedName(63)] }),
  mill.state({ objects: [flour, wheat] }, 500n, { odd: [{ kind: 'object', object: outsized }] }),
  new SourceLedger(vault.logId, vault.domainId, [[hand, 1n], [boy, 1n]]).state({ ...banked, accounts: [], objects: [box40, box25] }, 100n)] as const
const clerks = { kind: 'account' as const, principalId: clerk.principalId, resourceId: silver.resourceId, balance: 7n }

/** A ledger that configures both sources, an asset made against one of them, and a desk with 30 in its account. */
const importing = () => {
  const w = world()
  const desk = genesisObject('desk', { ownership: guardedBy(showing.ref), datum: encode(silver.resourceId) })
  return { ...w, desk, genesis: { ...w.genesis, programs: [...w.genesis.programs, wrapping.program, showing.program], resources: [...w.genesis.resources, wrapped], objects: [...w.genesis.objects, desk],
    accounts: [...w.genesis.accounts, has(accountOf(desk), w.usd, 30n)] } }
}
const SOURCES = [vault.source, mill.source]
/** `plan` with the imports it names, in order, for `to` to act on, and the fact that carries them. */
const carrying = (plan: IntentPlan, to: Imported['to'], ...carried: Carried[]): [IntentPlan, StepOptions] => [{ ...plan, imports: carried.map(x => ({ from: x.value, to })) }, { imports: carried }]

/** Imports: what of another ledger a transition may use, for whom, and once each. */
function imports(): Scenario[] {
  const w = importing(), s = new Scenario('imports', w.genesis, { sources: SOURCES })
  const wrap = (amount: bigint, index = 0n): IntentPlan => ({ ...by(dave), guards: policyOf(wrapped), takes: [make(wrapped, amount, dave, { policy: { redeemer: encode(index) } })] })
  const use = (at: Scenario, name: string, plan: IntentPlan, expected: string, carried: Carried[], o: StepOptions = {}, to: Imported['to'] = { supply: 0 }) => {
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
  use(s, 'an object with a datum of 4,097 bytes', wrap(40n), 'bounds:exceeded@5', [milled.carry(outsized)])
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
  no('an object that holds more', absent, early, { as: { ...box40, datum: encode(400n) } })
  no('an object at its next version', absent, early, { as: { ...box40, version: 1n } })
  no('an object in place of another', absent, later, { as: sack }, box25)
  // The box is in that state, but the path leads to another
  use(p, 'an object by the path of another', wrap(40n), absent + '@3', [later.carry(box25, { as: box40 })])
  no('an object the state no longer has', absent, early, { attestation: { domainStateRoot: later.carry(box40).value.attestation.domainStateRoot } }, sack)
  no('an account that holds more', absent, early, { as: { ...clerks, balance: 8n } }, clerks)
  no('an account of someone else', absent, early, { as: { ...clerks, principalId: warden.principalId } }, clerks)
  no('used, though said to be unused', absent, early, { as: unusedName(61) }, unusedName(60))
  use(p, 'and one that proves it', wrap(40n), 'accepted', [box])

  s.run('a reference that is not there, before a bad import', { ...wrap(40n), refs: [{ ...w.note, objectId: fixed(99) }], imports: [{ from: early.carry(box40, { by: [] }).value, to: { supply: 0 } }] }, 'object:not_found@3',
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

  use(s, 'minted against the box', wrap(40n), 'accepted', [early.carry(box40, { by: [warden, clerk, porter] })])
  // An import is called by its ledger and row, whichever cut proves it
  use(s, 'the same transition, on a later cut', wrap(40n), 'import:already_used@3', [later.carry(box40)])
  const again = wrap(40n)
  use(s, 'the box again', again, 'import:already_used@3', [box])
  use(s, 'the box again, from a later cut under other signatures', again, 'import:already_used@3', [later.carry(box40, { by: [clerk, teller, porter] })])
  use(s, 'the box again, beside another', wrap(25n), 'import:already_used@3', [later.carry(box25), box])
  use(s, 'the other box, read with a note and beside flour', { ...wrap(25n, 1n), refs: [w.note] }, 'accepted', [milled.carry(flour, { by: [miller, boy] }), later.carry(box25)])
  use(s, 'the flour again', wrap(25n, 1n), 'import:already_used@3', [milled.carry(flour)])
  s.run('destroyed again', { ...by(dave), guards: policyOf(wrapped), takes: [destroy(dave, wrapped, 40n, { policy: { redeemer: encode(0n) } })] })

  // Whose predicate acts on an import: nobody else can use it up
  const t = new Scenario('imports, by who acts on them', w.genesis, { sources: SOURCES })
  use(t, 'minted against the box', wrap(40n), 'accepted', [box])
  const at = (name: string, plan: IntentPlan, expected: string, to: Imported['to'], x = early.carry(sack), o: StepOptions = {}) => use(t, name, plan, expected, [x], o, to)
  const bad = 'import:bad_target@3', none = nothing, retarget = (kind: PredicateTarget['kind'], index: number): StepOptions => ({ edit: b => {
    b.readOnlyRefs = b.readOnlyRefs.map(r => r.kind === 'import' ? { ...r, target: { kind, index } } : r) } })
  at('for an object nothing guards', redone(w), bad, w.deed)
  at('for a mint no predicate judges', { ...by(alice), refs: [w.mint], takes: [make(w.usd, 1n, alice, { mint: w.mint })] }, bad, { supply: 0 })
  at('for a payment, as if it made something', pay(w, 1n), bad, { supply: 0 })
  at('for a mint that is not there', none, bad, { supply: 0 })
  at('for an input that is not there', none, bad, { supply: 0 }, undefined, retarget('input', 0))
  at('for a take that is not there', none, bad, { take: 0 })
  at('for a take of a person', pay(w, 1n), bad, { take: 0 })
  at('for what a mint gives, as if somebody took it', { ...by(alice), refs: [w.mint], takes: [make(w.usd, 1n, alice, { mint: w.mint })] }, bad, { take: 0 })
  at('for an output, whose predicate does run', { ...none, outputs: [{ ownership: gate, datum: UNIT, redeemer: encode(1n) }] }, bad, { supply: 0 }, undefined, retarget('output', 0))
  const fromDesk = { take: 0 }, take = (n: bigint, more: Partial<IntentPlan> = {}): IntentPlan => ({ ...by(dave), refs: [w.desk], takes: [give(accountOf(w.desk), w.usd, n, dave, { redeemer: encode(0n) })], ...more })
  const change = (desk: VersionedObject, index = 0n): IntentPlan => ({ ...by(dave), inputs: [{ object: desk, redeemer: encode(index) }], outputs: [{ ownership: desk.ownership, datum: desk.datum, successorOf: desk, redeemer: encode(0n) }] })
  const refusedHere = 'predicate:rejected(10)@5'
  at('a box the mint used up, for the desk\'s account', take(5n), 'accepted', fromDesk, early.carry(box40))
  at('the box again for its account', take(5n), 'import:already_used@3', fromDesk, later.carry(box40))
  const [desk] = at('the box for the desk itself', change(w.desk), 'accepted', w.desk, later.carry(box40)) as [VersionedObject]
  at('the box again for the desk, at its next version', change(desk), 'import:already_used@3', desk, early.carry(box40))
  at('something that keeps no amount', change(desk), refusedHere, desk, milled.carry(wheat))
  at('from a ledger nobody configured', change(desk), refusedHere, desk, early.carry(sack), { binding: { sources: [mill.source] } })
  at('from one who calls itself the vault', change(desk), refusedHere, desk, posing.carry(box25))
  use(t, 'what is for the account, shown to the desk', { ...change(desk), takes: take(1n).takes! }, refusedHere, [early.carry(sack)], {}, fromDesk)
  at('an account that holds less', take(8n, { refs: [desk] }), refusedHere, fromDesk, early.carry(clerks))
  at('an account that holds as much', take(7n, { refs: [desk] }), 'accepted', fromDesk, early.carry(clerks))
  at('the same account at the same time', take(1n, { refs: [desk] }), 'import:already_used@3', fromDesk, early.carry(clerks, { by: [warden, clerk, teller] }))
  at('the same account later', take(1n, { refs: [desk] }), 'accepted', fromDesk, later.carry(clerks))
  at('what nobody used', take(1n, { refs: [desk] }), 'accepted', fromDesk, early.carry(unusedName(60)))
  at('something else nobody used', take(1n, { refs: [desk] }), 'accepted', fromDesk, early.carry(unusedName(62)))
  // The value comes from a row and goes to somebody else, so nothing but the import touches the desk's account
  const [row] = t.lay('laid for the desk', { ...by(alice), takes: [give(alice, w.usd, 2n, alice, { laid: { terms: { by: { kind: 'one', principalId: accountOf(desk) }, of: w.usd.resourceId, least: 0n, per: null, only: null, from: 0n, until: { kind: 'days', number: 9n }, bound: false }, form: null } })] })
  const handed: IntentPlan = { ...by(dave), refs: [desk], takes: [{ from: { rowId: row! }, by: accountOf(desk), amount: 1n, to: dave.principalId, redeemer: encode(0n) }] }
  at('the desk takes from a row by what it is shown', handed, 'accepted', fromDesk, later.carry(unusedName(63)))
  at('the same again', { ...handed, takes: [{ ...handed.takes![0]!, to: bob.principalId }] }, 'import:already_used@3', fromDesk, later.carry(unusedName(63)))
  return [s, p, t]
}

/** Escrow between Alice and Bob with Carol as arbiter: GV-09 to and every refusal of the program. Alice has enough for two. */
export function escrowDeal(more: Partial<EscrowAgreement> = {}) {
  const w = world(), genesis = { ...w.genesis, accounts: w.genesis.accounts.map(a => a.amount === 100n ? { ...a, amount: 200n } : a) }
  const deal: EscrowAgreement = { buyer: alice.principalId, seller: bob.principalId, arbiter: carol.principalId, asset: { resourceId: w.usd.resourceId, amount: 100n },
    deadlineMs: 1500n, documentDigest: sha256(utf8('Purchase one desk for 100 USD.')), ...more }
  const agreement = signEscrowAgreement(LEDGER, deal, alice, bob), lock = lockEscrow(deal, agreement)
  /** `take` changes what leaves the escrow. */
  const settle = (box: VersionedObject, how: 'Release' | 'Refund', who: Signer, take: Partial<Taking> = {}, extra: Partial<IntentPlan> = {}): IntentPlan => {
    const plan = settleEscrow(box, deal, how, [who.principalId])
    return { ...plan, takes: plan.takes!.map(t => ({ ...t, ...take })), ...extra }
  }
  return { w, genesis, deal, agreement, lock, settle }
}
/** GV-09 and GV-10 (Spec 06 §5): locked at 200 with deadline 500, released at 300, nothing refused. */
export function lockAndRelease() {
  const e = escrowDeal({ deadlineMs: 500n }), s = new Scenario('escrow locked and released', e.genesis)
  s.now = 200n
  const [box] = s.run('GV-09 lock', e.lock) as [VersionedObject]
  s.run('GV-10 release', e.settle(box, 'Release', alice), 'accepted', { time: 300n })
  return { ...e, s, box }
}
function escrows(): Scenario[] {
  const { w, genesis, deal, lock, settle } = escrowDeal(), s = new Scenario('escrow', genesis)
  const relock = (name: string, code: number, plan: Partial<IntentPlan>) => s.run(name, { ...lock, ...plan }, `predicate:rejected(${code})@5`)
  const sign = (d: EscrowAgreement) => signEscrowAgreement(LEDGER, d, alice, bob)
  /** Under other terms, that both signed; Alice pays all the same. */
  const terms = (d: Partial<EscrowAgreement>): Partial<IntentPlan> => {
    const changed = { ...deal, ...d }, st = sign(changed)
    return { statements: [st], outputs: lockEscrow(changed, st).outputs! }
  }
  relock('locked under no agreement', 1003, { statements: [] })
  relock('locked under another agreement', 1003, { statements: [sign({ ...deal, deadlineMs: 1600n })] })
  relock('locked under an agreement of other terms', 1003, { statements: [sign({ ...deal, deadlineMs: 1600n })],
    outputs: lockEscrow(deal, sign({ ...deal, deadlineMs: 1600n })).outputs! })
  relock('locked by someone who is not the buyer', 1002, terms({ buyer: carol.principalId }))
  relock('locked after the deadline', 1002, terms({ deadlineMs: 900n }))
  relock('sold to oneself', 1002, terms({ seller: alice.principalId }))
  relock('locked for more than it gets', 1004, terms({ asset: { ...deal.asset, amount: 101n } }))
  relock('locked for something else than it gets', 1004, { takes: [{ ...lock.takes![0]!, from: { owner: alice.principalId, resourceId: unit(w.art, 1).resourceId }, amount: 1n }] })
  relock('locked with nothing in it', 1004, { takes: [] })
  const [box] = s.run('locked', lock) as [VersionedObject], [other] = s.run('a second lock', { ...lock, takes: [...lock.takes!, give(alice, unit(w.art, 1), 1n, dave)] }) as [VersionedObject]
  s.now = 1300n
  const refused = (name: string, code: number, plan: IntentPlan, o = {}) => s.run(name, plan, `predicate:rejected(${code})@5`, o), its = accountOf(box)
  refused('released by the seller', 1006, settle(box, 'Release', bob))
  refused('refunded early by the buyer', 1007, settle(box, 'Refund', alice))
  refused('a power to act for it', 1001, { ...by(alice), refs: [box], outputs: [{ ...to(dave), capability: capability({ principalId: its }, acting(its)), grant: { redeemer: UNIT } }] })
  refused('paid to a contract', 1008, settle(box, 'Release', alice, { to: { output: 0 } }, { inputs: [], refs: [box], outputs: [{ ownership: gate, datum: UNIT, redeemer: encode(1n) }] }))
  refused('paid to the arbiter', 1008, settle(box, 'Release', carol, { to: carol.principalId }))
  refused('destroyed', 1008, settle(box, 'Release', alice, { to: { supply: w.usd.resourceId } }))
  refused('paid under terms that somebody else wrote', 1008, settle(box, 'Release', alice, { laid: { terms: { by: { kind: 'one', principalId: alice.principalId }, of: w.usd.resourceId, least: 0n, per: null, only: null, from: 0n, until: forDays(9), bound: true }, form: null } }))
  refused('ended with something left', 1009, settle(box, 'Release', alice, { amount: 60n }))
  refused('ended with nothing paid', 1009, settle(box, 'Release', alice, {}, { takes: [] }))
  s.run('more than there is', settle(box, 'Release', alice, { amount: 101n }), 'row:too_little@4')
  const two = (takes: Taking[]): IntentPlan => ({ ...by(alice), inputs: [box, other].flatMap(o => settleEscrow(o, deal, 'Release', []).inputs!), takes })
  const pays = (o: VersionedObject, who = bob): Taking => give(accountOf(o), w.usd, 100n, who, { redeemer: UNIT })
  refused('two escrows, one payout', 1009, two([pays(box)]))
  refused('the second payout to a thief', 1008, two([pays(box), pays(other, dave)]))
  s.run('both payouts from the first', two([pays(box), pays(box)]), 'row:too_little@4')
  const last = s.branch('at the deadline'), at = s.branch('settled together'), arbiter = s.branch('released by the arbiter'), agreed = s.branch('refunded by the seller'), parts = s.branch('in parts')
  const both: IntentPlan = { ...two([pays(other), pays(box), give(bob, w.gold, 7n, carol)]), ...by(alice, bob) }
  at.run('two escrows, two payouts, and a payment beside them', both)
  at.run('one of them again', settle(box, 'Release', alice), 'object:already_consumed@3')
  arbiter.run('released', settle(box, 'Release', carol))
  agreed.run('refunded', settle(box, 'Refund', bob))
  const part = (how: 'Release' | 'Refund', who: Signer, of: bigint, left: bigint) => settleEscrow(box, deal, how, [who.principalId], { of, left })
  parts.run('30 for the seller, the escrow as it was', part('Release', alice, 30n, 70n))
  parts.run('20 back, as the seller says', part('Refund', bob, 20n, 50n))
  parts.run('somebody pays 5 in', { ...by(alice), takes: [give(alice, unit(w.art, 2), 1n, its), give(carol, w.usd, 5n, its)], signers: [alice.principalId, carol.principalId].sort(bySort) })
  parts.run('the 50 that were left', part('Release', alice, 50n, 0n), 'predicate:rejected(1009)@5')
  parts.run('and all that is there', part('Release', alice, 55n, 0n))
  // A millisecond either side of the deadline
  for (const [time, release, refund] of [[1499n, 'accepted', 1007], [1500n, 1005, 'accepted'], [1501n, 1005, 'accepted']] as const)
    for (const [how, answer] of [['Release', release], ['Refund', refund]] as const)
      if (answer !== 'accepted') last.run(`${how} at ${time}`, settle(box, how, alice), `predicate:rejected(${answer})@5`, { time })
  const early = last.branch('released just before')
  early.run('Release at 1499', settle(box, 'Release', alice), 'accepted', { time: 1499n })
  const late = last.branch('refunded just after')
  late.run('Refund at 1501', settle(box, 'Refund', dave), 'accepted', { time: 1501n })
  last.run('Refund at 1500', settle(box, 'Refund', dave), 'accepted', { time: 1500n })

  const u = escrowDeal({ asset: { ...unit(w.art, 1), amount: 1n }, arbiter: null }), art = new Scenario('escrow of a unit', u.genesis)
  const [works] = art.run('locked', u.lock) as [VersionedObject]
  art.run('no arbiter was named', u.settle(works, 'Release', carol), 'predicate:rejected(1006)@5')
  art.run('released', u.settle(works, 'Release', alice))
  return [lockAndRelease().s, s, at, arbiter, agreed, parts, last, early, late, art]
}

/** Acts: an arbiter lets someone else decide, by an `ActCap` the escrow program checks. */
export function actScenarios(): Scenario[] {
  const { w, genesis, agreement, lock, settle } = escrowDeal(), s = new Scenario('acts', genesis)
  const [box] = s.run('locked', lock) as [VersionedObject]
  const decide = acting(carol.principalId, { scope: ESCROW_RELEASE_SCOPE, targetObjectId: box.objectId })
  const [plain, bound] = s.run('granted', { ...by(carol), outputs: [
    { ...to(dave), capability: capability(carol, decide, { delegationDepth: 1, limits: { total: 100n, perTx: null, period: null } }) },
    { ...to(dave), capability: capability(carol, { ...decide, targetObjectId: null, boundDigest: statementDigest(agreement.core) }) }] }) as [VersionedObject, VersionedObject]
  const grant = (name: string, c: Partial<ActSpec>, more: Partial<Capability> = {}, who = carol) =>
    s.run(name, { ...by(who), outputs: [{ ...to(dave), capability: capability({ principalId: c.grantor ?? carol.principalId }, { ...decide, ...c }, more) }] })[0]!
  const act = (cap: VersionedObject, amount = 100n, more: Partial<IntentPlan> = {}, who = dave) =>
    settle(box, 'Release', who, {}, { refs: [cap], uses: [{ capability: cap, act: { take: 0 }, amount }], ...more })
  const refused = 'predicate:rejected(1006)@5', retarget = (target: PredicateTarget): StepOptions => ({ edit: b => { const { use } = b.capabilityUses[0]!; if (use.kind === 'act') use.target = target } })
  s.run('without using it', act(plain, 100n, { uses: [] }), refused)
  s.run('for another amount', act(plain, 99n), refused)
  s.run('for nothing', act(plain, 0n), 'capability:zero_amount@3')
  s.run('for more than its total', act(plain, 101n), 'capability:quantitative_exceeded@3')
  s.run('by someone who does not hold it', act(plain, 100n, {}, bob), 'capability:not_held@3')
  s.run('for another scope', act(grant('of another scope', { scope: 'escrow.refund' })), refused)
  s.run('granted by someone who is no arbiter', act(grant('by Alice\'s friend', { grantor: bob.principalId }, {}, bob)), refused)
  s.run('bound to another agreement', act(grant('bound elsewhere', { boundDigest: fixed(6) })), refused)
  s.run('for another object', act(grant('of another target', { targetObjectId: w.deed.objectId })), 'capability:scope_violation@3')
  s.run('by a capability for something else', act(w.mint), 'capability:scope_violation@3')
  s.run('on an input that is not there', act(plain), 'intent:malformed_inputs@3', retarget({ kind: 'input', index: 1 }))
  s.run('on a supply that is not touched', act(bound), 'intent:malformed_inputs@3', retarget({ kind: 'supply', index: 0 }))
  s.run('on the escrow instead of what it pays', act(bound), refused, retarget({ kind: 'input', index: 0 }))
  const free = grant('unlimited', { targetObjectId: null }), uses = (...amounts: bigint[]) => amounts.map(amount => ({ capability: free, act: { take: 0 }, amount }))
  s.run('17 acts', act(free, 1n, { uses: uses(...times(17, () => 1n)) }), 'intent:malformed_inputs@3')
  s.run('acts that sum over 2^256', act(free, 1n, { uses: uses(MAX_U256, 1n) }), 'capability:quantitative_exceeded@3')
  const child = (c: Partial<ActSpec>, more: Partial<Capability> = {}): IntentPlan => ({ ...by(dave), refs: [plain], outputs: [{ ...to(bob),
    capability: { ...plain.capability!, spec: { ...decide, ...c }, lineage: [plain.objectId], delegationDepth: 0, limits: none, ...more } }] })
  s.run('delegated for any object', child({ targetObjectId: null }), 'capability:not_attenuated@4')
  s.run('delegated for another scope', child({ scope: 'other' }), 'capability:not_attenuated@4')
  const [handed] = s.run('delegated', child({ boundDigest: statementDigest(agreement.core) })) as [VersionedObject]
  const uncounted = s.branch('used up'), revoked = s.branch('revoked'), direct = s.branch('used by its holder'), tied = s.branch('bound to the agreement')
  // A use nothing limits is not counted, so no holder can fill a counter above it
  const most = (object: VersionedObject): IntentPlan => ({ ...by(dave, alice), refs: [free], inputs: [{ object }], uses: [{ capability: free, act: object, amount: MAX_U256 }], outputs: [to(alice)] })
  const [held] = uncounted.run('the most there is', most(w.deed)) as [VersionedObject]
  uncounted.run('and once more', most(held))
  uncounted.run('all of the limited one', act(plain))
  revoked.run('by the arbiter', { ...by(carol), revoke: [plain] })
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
  const over = 'bounds:exceeded@1', plain = nothing
  at('two payments out of one account', pay(w, 60n, 40n), {}, bytes => 2_000n + bytes + 1_000n * (1n + 2n), [over, 'accepted'])
  at('a predicate', { ...by(alice), inputs: [{ object: w.locked, redeemer: encode(1n), fuel: 5_000n }], outputs: [to(alice)] }, {},
    bytes => 2_000n + bytes + 10_000n * 2n + 40_000n + 5_000n, [over, 'accepted'])
  at('three units made', { ...by(alice), refs: [w.mint], takes: [7, 8, 9].map(n => makeUnit(w.art, n, alice, { mint: w.mint })) }, {},
    bytes => 2_000n + bytes + 10_000n * (1n + 3n) + 1_000n * (3n + 3n), [over, 'accepted'])
  at('a definition', { ...plain, definitions: [descriptor(alice, 'more')] }, {}, bytes => 2_000n + bytes + 10_000n + 1_000n, [over, 'accepted'])
  at('a program', { ...plain, programs: [halving.program] }, { binding: { programs: 'open' } }, bytes => 2_000n + bytes + 10_000n + 40_000n, [over, 'predicate:programs_closed@3'])
  at('a revocation', { ...nothing, revoke: [w.mint] }, {}, bytes => 2_000n + bytes + 10_000n * 2n, [over, 'accepted'])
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
  const w = world(), s = new Scenario('naming', w.genesis)
  const unnamed = (b: IntentBody) => { b.guards = [] }, not = 'topic:not_named', gone = 'object:not_found@3', shape = 'intent:malformed_inputs@1'
  const open: IntentPlan = { signers: [], inputs: [{ object: w.locked, redeemer: encode(1n) }], outputs: [to(dave)] }
  s.run('an object, not what guards it', open, not + '@1', { edit: unnamed })
  s.run('the same at a version it never had', { ...open, inputs: [{ object: { ...w.locked, version: 3n }, redeemer: encode(1n) }] }, not + '@1', { edit: unnamed })
  s.run('and with its guard', { ...open, inputs: [{ object: { ...w.locked, version: 3n }, redeemer: encode(1n) }] }, gone)
  s.run('a mint, not what decides over it', { ...by(alice), refs: [w.mint], takes: [make(w.governed, 3n, alice, { mint: w.mint, policy: { redeemer: encode(0n) } })] }, not + '@1')
  const drawn: IntentPlan = { ...by(dave), refs: [w.locked], takes: [give(accountOf(w.locked), w.usd, 4n, dave, { redeemer: encode(0n) })] }
  s.run('an account, not what guards the object it belongs to', drawn, not + '@5', { edit: unnamed })
  s.run('an object that is only read, and has nothing to say', { ...nothing, refs: [w.locked] })
  s.run('with all of it named', drawn)
  s.run('programs that decide nothing here, one of them unknown', { ...nothing, guards: [counting.ref, fixed(9)] })
  s.run('programs out of order', { ...nothing, guards: [counting.ref, fixed(9)] }, shape, { edit: b => { b.guards.reverse() } })
  s.run('a program twice', { ...nothing, guards: [fixed(9)] }, shape, { edit: b => { b.guards.push(fixed(9)) } })
  s.run('65 programs', nothing, 'bounds:exceeded@1', { edit: b => { b.guards = some(65) } })
  s.run('64 programs', nothing, 'accepted', { edit: b => { b.guards = some(64) } })
  for (const [who, holder] of [['somebody else', bob.principalId], ['nobody', null]] as const) {
    s.run('an input as if it lay with ' + who, redone(w), gone, { edit: b => { b.consumedInputs[0]!.object.holder = holder } })
    s.run('a reference as if it lay with ' + who, { ...nothing, refs: [w.lease] }, gone, { edit: b => { const [r] = b.readOnlyRefs; if (r?.kind === 'object') r.objectRef.holder = holder } })
  }
  s.run('what can never change, as if somebody had it', { ...nothing, refs: [w.note] }, gone, { edit: b => { const [r] = b.readOnlyRefs; if (r?.kind === 'object') r.objectRef.holder = alice.principalId } })
  const id = onceId(null, new Uint8Array(28).fill(80)), at = accountOf(w.locked)
  s.run('carried out in the name of who does not sign', { ...nothing, once: { at: bob.principalId } }, 'once:not_by_its_account@5')
  s.run('of a contract that is only read', { ...nothing, refs: [w.locked], once: { at } }, 'once:not_by_its_account@5')
  s.run('of one that decides here', { ...drawn, once: { at, id } })
  s.run('that again', { ...drawn, once: { at, id } }, 'once:done@1')
  s.run('that again, and its guard not named', { ...open, once: { at, id } }, not + '@1', { edit: unnamed })
  s.run('of one that is used up', { ...open, once: { at, id: onceId(null, new Uint8Array(28).fill(81)) } })
  return [s]
}

const MINUTE = 60_000n
/** How long something can be tried, and what becomes of its mark (Spec 14 §3). */
function marks(): Scenario[] {
  const w = world(), s = new Scenario('marks', w.genesis), PERIOD = 32 * 24 * 60, ms = (minute: number) => BigInt(minute) * MINUTE
  const one = (until: number, n: number, more: Partial<IntentPlan> = {}): IntentPlan => ({ ...nothing, once: { id: onceId(until, new Uint8Array(28).fill(n)) }, validUntilMs: ms(until), ...more })
  s.now = ms(10)
  s.run('with no end of its own', one(20, 1), 'once:window@1', { edit: b => { b.validUntilMs = null } })
  s.run('with an end after that of its id', one(20, 1), 'once:window@1', { edit: b => { b.validUntilMs = ms(20) + 1n } })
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
  const seat = genesisObject('seat', { ownership, datum: datum! }), s = new Scenario('roles', { ...w.genesis, programs: [...w.genesis.programs, office],
    objects: [...w.genesis.objects, seat], accounts: [...w.genesis.accounts, has(accountOf(seat), w.usd, 9n)] }, { caps: [[alice.principalId, role], [bob.principalId, role]] })
  // One payment, whoever signs it and whoever approves of it
  const once = { at: accountOf(seat), id: onceId(null, sha256(utf8('one payment')).slice(4)) }
  const spend = (...who: Signer[]): IntentPlan => ({ ...payAll(asTreasury(seat, by(...who).signers), [{ to: dave.principalId, resourceId: w.usd.resourceId, amount: 9n }]), once })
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
export const groups = [syntax, naming, marks, counted, encodings, roles, references, capabilities, supplies, accounts, grantsByObjects, forged, predicates, decided, imports, escrows, actScenarios]
export const vectors = (): Scenario[] => groups.flatMap(group => group())

// ---- Generated transitions --------------------------------------------------------------------

/** A ledger and `length` transitions on it that mostly make sense, each changed a little now and then. */
export function generated(seed: number, length: number): Scenario {
  const r = random(seed), b = world()
  const w = { ...b, genesis: { ...b.genesis, programs: [...b.genesis.programs, wrapping.program], resources: [...b.genesis.resources, wrapped],
    accounts: [...b.genesis.accounts.map(a => ({ ...a, amount: 'unit' in a ? 1n : a.amount * 5n })), ...[carol, dave].map(who => has(who, b.gold, 30n))] } }
  const s = new Scenario('generated ' + seed, w.genesis, { sources: SOURCES, programs: r.chance(0.5) ? 'open' : 'genesis', revoked: r.chance(0.08) ? [dave.principalId] : [] })
  let live: VersionedObject[] = [...w.genesis.objects]
  const minted = { unit: 10 }, past: IntentPlan[] = [], abroad = random(seed + 0x10000), entering = random(seed + 0x20000), pool = importable()
  for (let i = 0; i < length; i++) {
    const plan = past.length && r.chance(0.04) ? r.pick(past) : withImports(abroad, pool, generatedPlan(r, w, live, s.accounts(), minted))
    const edit = r.chance(0.12) ? change(r) : undefined
    s.now += BigInt(r.below(300))
    // Mostly somebody who signs it enters it, and now and then a signature is there that should not be, or none where one should
    const author = entering.chance(0.2) ? undefined : (entering.chance(0.9) && SIGNERS.find(x => plan.signers.some(id => toHex(id) === toHex(x.principalId))) || entering.pick(SIGNERS)).publicKey
    const slip = entering.chance(0.05) ? entering.pick([(x: Uint8Array | null) => x && null, (x: Uint8Array | null) => x ?? new Uint8Array(3309)]) : undefined
    const outputs = s.run('step', plan, null, { ...(edit ? { edit } : {}), ...(author ? { author } : {}), ...(slip ? { tamper: i => ({ ...i, signatures: i.signatures.map(slip) }) } : {}),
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
  const takes = [...plan.takes ?? []], minting = r.chance(0.7)
  // Mostly what a predicate judges: only that has a redeemer
  const judged = (x: Judged) => x.redeemer || r.chance(0.1)
  const others: Imported['to'][] = [...(plan.inputs ?? []).filter(judged).map(x => x.object), ...takes.flatMap((x, take) => judged(x) ? [{ take }] : [])]
  if (!minting && !others.length) return plan
  const imports = named.map(from => ({ from, to: minting && (!others.length || r.chance(0.8)) ? { supply: takes.length } : r.pick(others) }))
  return { ...plan, imports, ...(minting ? { guards: [...plan.guards ?? [], ...(r.chance(0.95) ? policyOf(wrapped) : [])],
    takes: [...takes, make(wrapped, r.pick([40n, 40n, 25n]), r.pick(SIGNERS), { policy: { redeemer: encode(BigInt(r.below(2))) } })] } : {}) }
}
const ownerOf = (o: VersionedObject) => o.ownership.kind === 'person' ? o.ownership.principalId : null
const isGuarded = (o: VersionedObject) => o.ownership.kind === 'program'
function generatedPlan(r: Random, w: World, live: readonly VersionedObject[], held: readonly Holding[], minted: { unit: number }): IntentPlan {
  const same = (a: Uint8Array, b: Uint8Array) => toHex(a) === toHex(b)
  const caps = live.filter(o => o.capability), signers = new Map<string, Uint8Array>(), sign = (p: Uint8Array | null) => { if (p && SIGNERS.some(s => same(s.principalId, p)) && r.chance(0.95)) signers.set(toHex(p), p) }
  const inputs = r.some(live.filter(o => !o.capability && o.ownership.kind !== 'nobody'), 2), guardedLive = live.filter(isGuarded)
  const guardedOf = (p: Uint8Array) => guardedLive.find(o => same(accountOf(o), p)), refs = new Map<string, VersionedObject>(), read = (o: VersionedObject) => { refs.set(toHex(o.objectId), o); return o }
  const pending: ((outputs: bigint) => void)[] = []
  const said = (): Judged => { const right = r.chance(0.92), x: Judged = {}; pending.push(n => { x.redeemer = encode(right ? n : n + 1n) }); return x }
  // Mostly within what an account holds, and one more now and then. An object's account is drawn on by reading or consuming the object, but for a slip
  const takes: (Omit<Taking, 'to'> & { to: RowTo; judged?: Judged; policy?: Judged })[] = [], uses: NamedUse[] = []
  for (const x of r.chance(0.8) ? r.some(held, 3) : []) {
    const left = r.chance(0.06) ? x.amount + 1n : 1n + BigInt(r.below(Number(x.amount))), object = guardedOf(x.owner), collection = [1, 2, ...times(minted.unit, i => i)].find(n => same(unit(w.art, n).resourceId, x.resourceId))
    if (!object) sign(x.owner)
    else if (!inputs.includes(object) && r.chance(0.95)) { if (r.chance(0.6)) read(object); else inputs.push(object) }
    for (const amount of left > 1n && r.chance(0.4) ? [left / 2n, left - left / 2n] : [left]) {
      const burns = r.chance(0.12), governed = same(x.resourceId, w.governed.resourceId)
      const back = collection === undefined ? { supply: x.resourceId } : { supply: w.art.resourceId, unit: unitId(r.chance(0.95) ? collection : 1) }
      takes.push({ from: { owner: x.owner, resourceId: x.resourceId }, amount, to: burns ? back : guardedLive.length && r.chance(0.25) ? accountOf(r.pick(guardedLive)) : r.pick(SIGNERS).principalId,
        ...(object && r.chance(0.97) ? { judged: said() } : {}), ...(burns && governed ? { policy: said() } : {}) })
    }
  }
  const minter = caps.filter(c => c.capability!.spec.kind === 'MintCap')
  if (minter.length && r.chance(0.35)) {
    const mint = read(r.pick(minter)), of = r.pick([w.usd, w.usd, w.art, w.capped, w.governed]), who = r.pick(SIGNERS)
    takes.push(of === w.art ? makeUnit(of, r.chance(0.9) ? minted.unit++ : 1, who, { mint }) : make(of, BigInt(1 + r.below(30)), who, { mint, ...(of === w.governed ? { policy: said() } : {}) }))
    sign(ownerOf(mint))
  }
  for (const o of inputs) sign(ownerOf(o))
  const successors = inputs.filter(o => !isGuarded(o)), ongoing = inputs.filter(isGuarded)
  const outputs: (NewOutput & { judged?: Judged })[] = times(r.below(3), () => {
    if (!r.chance(0.35)) return { ...to(r.pick(SIGNERS)), ...(r.chance(0.3) && successors.length ? { successorOf: successors.pop()! } : {}) }
    return { ownership: gate, datum: UNIT, judged: said(), ...(ongoing.length && r.chance(0.6) ? { successorOf: ongoing.pop()! } : {}) }
  })
  // Some of what moves goes to a contract that begins here, and once in a while to something that is none
  takes.forEach(t => { if (outputs.length && !('supply' in t.to) && r.chance(0.25)) { const output = r.below(outputs.length); if (outputs[output]!.datum || r.chance(0.05)) t.to = { output } } })
  if (r.chance(0.25)) {
    const grantor = r.pick(SIGNERS), root = r.chance(0.5) || !caps.length
    const limits = { total: r.chance(0.5) ? BigInt(1 + r.below(100)) : null, perTx: r.chance(0.3) ? 20n : null, period: r.chance(0.3) ? { lengthMs: 500n, amount: 30n } : null }
    if (root) {
      // Now and then a guarded object grants, read or consumed here, but for a slip
      const object = guardedLive.length && r.chance(0.4) ? r.pick(guardedLive) : undefined, from = object ? accountOf(object) : grantor.principalId
      if (!object) sign(from)
      else if (!inputs.includes(object) && r.chance(0.95)) read(object)
      outputs.push({ ...to(r.pick(SIGNERS)), ...(object && r.chance(0.95) ? { grant: said() } : {}), capability: capability({ principalId: from }, acting(from), { limits, delegationDepth: r.below(3) }) })
    } else {
      const parent = read(r.pick(caps)), c = parent.capability!
      sign(ownerOf(parent))
      outputs.push({ ...to(r.pick(SIGNERS)), capability: { ...c, limits, lineage: [...c.lineage, parent.objectId], delegationDepth: Math.max(0, c.delegationDepth - 1) } })
    }
  }
  const actor = caps.find(c => c.capability!.spec.kind === 'ActCap'), on: NamedUse['act'][] = [...inputs, ...takes.flatMap((t, take) => t.judged ? [{ take }] : [])]
  if (actor && on.length && r.chance(0.4)) {
    uses.push({ capability: read(actor), act: r.pick(on), amount: BigInt(1 + r.below(40)) })
    sign(ownerOf(actor))
  }
  const byObjects = caps.filter(c => { const { spec } = c.capability!; return 'grantor' in spec && guardedOf(spec.grantor) })
  const gone = byObjects.length && r.chance(0.2) ? r.pick(byObjects) : caps.length && r.chance(0.05) ? r.pick(caps) : undefined, revoke: (Cap & Judged)[] = []
  let revoked: Judged | undefined
  if (gone) {
    const c = gone.capability!.spec, whose = 'grantor' in c ? c.grantor : alice.principalId, object = guardedOf(whose)
    if (!object) sign(whose)
    else {
      if (!inputs.includes(object)) read(object)
      revoked = said()
    }
  }
  if (r.chance(0.1)) sign(r.pick(SIGNERS).principalId)
  const guardedInputs = inputs.map(object => ({ object, judged: isGuarded(object) ? said() : {} }))
  const definitions = r.chance(0.05) ? [descriptor(alice, 'made ' + r.below(4))] : []
  if (definitions.length) sign(alice.principalId)
  if (!signers.size && !inputs.length) sign(alice.principalId)
  for (const say of pending) say(BigInt(outputs.length))
  if (gone) revoke.push({ objectId: gone.objectId, version: gone.version, capability: gone.capability, ...revoked })
  const governed = takes.some(t => t.policy)
  return { signers: [...signers.values()], inputs: guardedInputs.map(({ object, judged }) => ({ object, ...judged })), takes: takes.map(({ judged, ...t }) => ({ ...t, ...judged })), refs: [...refs.values()].filter(o => !inputs.includes(o)), uses,
    outputs: outputs.map(({ judged, ...o }) => ({ ...o, ...judged })), revoke, definitions, guards: governed && r.chance(0.95) ? policyOf(w.governed) : [],
    programs: r.chance(0.03) ? [counting.program] : [], ...r.chance(0.2) && { once: { id: onceId(null, new Uint8Array(28).fill(200 + r.below(20))) } } }
}
/** Everything that a redeemer can stand beside, but for grants and supplies. */
const judgedIn = (b: IntentBody): { redeemer: Redeemer | null }[] => [...b.consumedInputs, ...b.proposedOutputs, ...b.takes, ...b.revocations]
/** One change to a body that a wallet would not make. */
const change = (r: Random): ((b: IntentBody) => void) => r.pick<(b: IntentBody) => void>([
  b => { const t = b.takes[0]; if (t) t.amount += 1n },
  b => { b.proposedOutputs.pop() },
  b => { b.takes.pop() },
  b => { for (const t of b.takes) t.amount = 0n },
  b => { b.takes.reverse() },
  b => { b.rows.reverse() },
  b => { b.rows.push(...b.rows.slice(0, 1)) },
  b => { for (const t of b.takes) t.by = r.pick(SIGNERS).principalId },
  b => { for (const t of b.takes) t.to = { kind: 'output', index: r.below(3) } },
  b => { if (b.proposedOutputs.length) b.proposedOutputs.push(structuredClone(b.proposedOutputs[0]!)) },
  b => { b.consumedInputs.pop() },
  b => { for (const x of b.consumedInputs) x.object.version += 1n },
  b => { b.readOnlyRefs.pop() },
  b => { b.capabilityUses.pop() },
  b => { (judgedIn(b).length ? r.pick(judgedIn(b)) : { redeemer: null } as { redeemer: Redeemer | null }).redeemer = null },
  b => { b.guards.pop() },
  b => { b.guards.push(fixed(9)) },
  b => { b.once.at = r.pick(SIGNERS).principalId },
  b => { for (const x of b.consumedInputs) x.object.holder = r.pick([null, r.pick(SIGNERS).principalId]) },
  b => { for (const x of b.capabilityUses) x.capRef.giver = r.pick(SIGNERS).principalId },
  b => { (judgedIn(b).length ? r.pick(judgedIn(b)) : { redeemer: null } as { redeemer: Redeemer | null }).redeemer = { value: encode(BigInt(r.below(3))), fuelLimit: 100n } },
  b => { for (const { redeemer } of judgedIn(b)) if (redeemer) redeemer.fuelLimit = BigInt(r.below(12)) },
  b => { for (const o of b.proposedOutputs) if (o.capability) o.capability.delegationDepth = 8 },
  b => { for (const o of b.proposedOutputs) if (o.capability) o.capability.limits.total = 0n },
  b => { b.validUntilMs = BigInt(r.below(4000)) },
])
