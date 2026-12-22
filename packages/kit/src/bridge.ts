import {
  bytesToU256, equalBytes, expectTag, fixedBytes, isUnits, sha256, toHex, u256ToBytes, utf8, asRecord, decodeLedgerCbor,
  type ObjectImport, type ResourceDescriptor, type ResourceEntry, type VersionedObject,
} from '@chronolog-ledger/core'
import { Bytes32Ty, recordTy, U256Ty, UnitTy, variantTy, type Program } from '@chronolog-ledger/crl-ref'
import { asset, transfer } from './assets.js'
import { action, none, wire, type Guarding } from './codec.js'
import { and, held, id, no, not, paysTo, predicate, reject, rules, tx, u256, u64, when, yes, type Term } from './dsl.js'
import type { IntentPlan, NewOutput } from './intent.js'

/**
 * An asset of one ledger used on another. At `home`, where the asset is issued, whoever sends some
 * away puts it into a reserve and leaves a message saying how much and to whom. On the `away`
 * ledger the message, imported with its proof, mints as much of a wrapped asset for that person.
 * Burning the wrapped asset leaves a message there, and importing that one at home pays out of the
 * reserve. What circulates away is thus never more than the reserve holds.
 *
 * Anyone may carry a message; it pays only whom it names, once. Neither ledger runs the other: each
 * believes the committee its config names for the other (`ImportSource`), and that ledger's genesis.
 * A committee that signs a false state can empty the reserve or mint out of nothing.
 *
 * Messages stay for good, so one can be proven from any later state. A reserve is many objects, so
 * two payouts meet only when they draw on the same one.
 */
export interface Side { readonly logId: Uint8Array; readonly domainId: string }
export interface BridgeTerms {
  /** The asset and the ledger it is issued on. Amounts only, no units. */
  readonly home: Side & { readonly resourceId: Uint8Array }
  /** Where the wrapped asset is issued, by whom and under what name. The issuer has no power over its supply. */
  readonly away: Side & { readonly issuer: Uint8Array; readonly name: string; readonly decimals?: number }
}
export interface Message { readonly to: Uint8Array; readonly amount: bigint }
export const BRIDGE_ERRORS: Readonly<Record<number, string>> = {
  1501: 'bridge:wrong_action', 1502: 'bridge:wrong_ledger', 1503: 'bridge:malformed', 1504: 'bridge:one_message', 1505: 'bridge:unbacked',
  1506: 'bridge:no_message', 1507: 'bridge:wrong_amount', 1508: 'bridge:wrong_payout' }

const MessageTy = recordTy({ amount: U256Ty, to: Bytes32Ty })
export const BridgeDatumTy = variantTy({ Message: MessageTy, Reserve: UnitTy })
const zero = u256(0n), one = u64(1n)
const at = (s: Side) => and(tx.logId.eq(id(s.logId)), tx.domain.eq(id(sha256(utf8(s.domainId)))))
const from = (x: Term, s: Side) => and(x.get('sourceLogId').eq(id(s.logId)), x.get('sourceDomainIdHash').eq(id(sha256(utf8(s.domainId)))))
/** Whether the bridge guards an object and judged its creation: only then does its datum mean anything. */
const guardedIn = (o: Term, guard: Term) => o.get('ownership').cases({ OwnedByPredicate: g => and(g.get('predicateRef').eq(guard), g.get('checkOnInit')) }, no)
const total = (xs: Term, of: (x: Term) => Term) => xs.fold(zero, (x, n) => n.add(of(x)).match(n, sum => sum))
const count = (xs: Term, test: (x: Term) => Term) => xs.fold(u64(0n), (x, n) => when(test(x), n.add(one).match(n, m => m), n))
const messageIn = (o: Term, test: (m: Term) => Term) => o.get('datumBytes').decode(BridgeDatumTy).has(d => d.cases({ Message: test }, no))
/** The transition acts on exactly one import, a message of the bridge's other side that `test` accepts. */
const received = (side: Side, guard: Term, test: (m: Term) => Term) => and(tx.imports.length().eq(one),
  tx.imports.at(u64(0n)).has(x => and(from(x, side), guardedIn(x, guard), messageIn(x, test))))
const change = (direction: 'Mint' | 'Burn', resource: Term) => total(tx.deltas, d => when(
  and(d.get('entry').get('resourceId').eq(resource), d.get('direction').cases({ [direction]: () => yes }, no)), d.get('entry').get('amount'), zero))

function predicates(home: BridgeTerms['home'], away: Side, wrapped: Uint8Array) {
  const asset = id(home.resourceId), claim = id(wrapped)
  const reserveIn = total(tx.inputs, o => when(o.get('ownership').cases({ OwnedByPredicate: g => g.get('predicateRef').eq(tx.self) }, no), held(o, asset), zero))
  const reserveOut = total(tx.outputs, o => when(guardedIn(o, tx.self), held(o, asset), zero))
  /** A message is true when it is made: at home as much was added to the reserve, away as much was burned. */
  const announced = (o: Term, amount: Term) => rules(
    [and(o.get('resources').length().eq(u64(0n)), not(o.get('hasCapability')), zero.lt(amount)), 1503],
    [count(tx.outputs, x => and(guardedIn(x, tx.self), x.get('resources').length().eq(u64(0n)))).eq(one), 1504],
    [when(at(home), reserveIn.add(amount).is(reserveOut), and(at(away), change('Mint', claim).eq(zero), change('Burn', claim).eq(amount))), 1505])
  /** The reserve holds nothing but the asset, and only at home. */
  const reserved = (o: Term) => rules([at(home), 1502],
    [and(not(o.get('hasCapability')), o.get('resources').length().eq(one), zero.lt(held(o, asset))), 1503])
  /** What leaves the reserve is what an unused message from the other side says, to whom it says. Only a reserve input counts the payment. */
  const paidOut = rules([at(home), 1502], [received(away, tx.self, () => yes), 1506],
    [received(away, tx.self, m => reserveOut.add(m.get('amount')).is(reserveIn)), 1507],
    [received(away, tx.self, m => m.get('amount').le(total(tx.outputs, o => when(and(paysTo(o, m.get('to')),
      o.get('allocatedTo').has(i => tx.inputs.at(i).has(x => x.get('ownership').cases({ OwnedByPredicate: g => g.get('predicateRef').eq(tx.self) }, no)))),
    held(o, asset), zero)))), 1508])
  const guard = predicate(BridgeDatumTy, UnitTy, d => tx.target.cases({
    Input: () => d.cases({ Reserve: () => paidOut }, reject(1501)),
    OutputInit: i => tx.outputs.at(i).match(reject(1501), o => d.cases({ Message: m => announced(o, m.get('amount')), Reserve: () => reserved(o) })),
  }, reject(1501)))
  const guardRef = id(guard.ref[1]), minted = change('Mint', claim), burned = change('Burn', claim)
  /** The wrapped asset's policy: minted against a message from home, for whom it names; burned only with a message to home. */
  const policy = predicate(UnitTy, UnitTy, () => when(not(at(away)), reject(1502), when(burned.eq(zero),
    rules([received(home, guardRef, () => yes), 1506], [received(home, guardRef, m => m.get('amount').eq(minted)), 1507],
      [received(home, guardRef, m => m.get('amount').le(total(tx.outputs, o => when(and(paysTo(o, m.get('to')), o.get('allocatedTo').isNone()), held(o, claim), zero)))), 1508]),
    rules([and(minted.eq(zero), tx.outputs.any(o => and(guardedIn(o, guardRef), messageIn(o, m => m.get('amount').eq(burned))))), 1506]))))
  return { guard, policy }
}

const UNIT = wire({ _unit: true })
const owner = (principalId: Uint8Array) => ({ kind: 'ownedByPrincipal' as const, principalId })

/** Both sides of one bridge, from its terms alone: everyone who knows them gets the same programs and the same wrapped asset. */
export class Bridge {
  /** Guards the reserve and the messages; both ledgers must know it. */
  readonly guard: { readonly program: Program; readonly ref: readonly ['cas', Uint8Array] }
  /** Decides the wrapped asset's supply; the `away` ledger must know it. */
  readonly policy: { readonly program: Program; readonly ref: readonly ['cas', Uint8Array] }
  /** The wrapped asset, to define on the `away` ledger. */
  readonly wrapped: ResourceDescriptor
  constructor(readonly terms: BridgeTerms) {
    const { home, away } = terms
    if (equalBytes(home.logId, away.logId) && home.domainId === away.domainId) throw new TypeError('bridge: one ledger')
    const base = asset({ ...away, authorityCutMs: 0n }, away.issuer, { name: away.name, ...(away.decimals === undefined ? {} : { decimals: away.decimals }) })
    const { guard, policy } = predicates(home, away, base.resourceId)
    this.guard = guard
    this.policy = policy
    this.wrapped = { ...base, supplyPolicy: 'predicate-controlled', policyPredicateRef: policy.ref }
  }
  private readonly ownership = () => ({ kind: 'ownedByPredicate' as const, predicateRef: this.guard.ref, paramsDigest: none, checkOnInit: true })
  private message = (m: Message): NewOutput => ({ ownership: this.ownership(), datum: wire(['Message', { amount: u256ToBytes(m.amount), to: m.to }]), redeemer: UNIT })
  private reserve = (amount: bigint): NewOutput => ({ ownership: this.ownership(), datum: action('Reserve'), redeemer: UNIT,
    resources: [{ resourceId: this.terms.home.resourceId, amount }] })

  /** At home: send `amount` of what `sender` owns in `objects` to `to` on the other ledger. Output 0 is the message to import there. */
  send(objects: readonly VersionedObject[], sender: Uint8Array, m: Message): IntentPlan {
    const [, ...rest] = transfer(objects, sender, sender, { resourceId: this.terms.home.resourceId, amount: m.amount }).outputs!
    return { signers: [sender], inputs: objects.map(object => ({ object })), outputs: [this.message(m), this.reserve(m.amount), ...rest] }
  }
  /** Away: mint what a message from home announces, for whom it names. `by` only carries it. */
  receive(x: ObjectImport, by: Uint8Array): IntentPlan {
    const m = this.expect(x), entry: ResourceEntry = { resourceId: this.wrapped.resourceId, amount: m.amount }
    return { signers: [by], imports: [x], deltas: [{ entry, direction: 'mint', capability: null, redeemer: UNIT }],
      outputs: [{ ownership: owner(m.to), resources: [entry] }] }
  }
  /** Away: burn `amount` of the wrapped asset, for `to` to be paid at home. Output 0 is the message to import there. */
  sendBack(objects: readonly VersionedObject[], sender: Uint8Array, m: Message): IntentPlan {
    const entry: ResourceEntry = { resourceId: this.wrapped.resourceId, amount: m.amount }, [, ...rest] = transfer(objects, sender, sender, entry).outputs!
    return { signers: [sender], inputs: objects.map(object => ({ object })), deltas: [{ entry, direction: 'burn', capability: null, redeemer: UNIT }],
      outputs: [this.message(m), ...rest] }
  }
  /** At home: pay what a message from the other ledger announces, out of `reserves` that hold enough; the rest stays in the reserve. */
  payOut(x: ObjectImport, reserves: readonly VersionedObject[], by: Uint8Array): IntentPlan {
    const m = this.expect(x), rest = reserves.reduce((n, o) => n + this.reserveIn(o), 0n) - m.amount
    if (rest < 0n || !reserves.length) throw new TypeError('bridge: reserve too small')
    return { signers: [by], imports: [x], inputs: reserves.map(object => ({ object, redeemer: UNIT })),
      outputs: [{ ownership: owner(m.to), resources: [{ resourceId: this.terms.home.resourceId, amount: m.amount }], allocatedTo: reserves[0]! },
        ...(rest ? [this.reserve(rest)] : [])] }
  }

  /** Whether an object is a message of this bridge or part of its reserve. */
  guards(o: Guarding): boolean { return this.readMessage(o) !== null || this.datum(o)?.name === 'Reserve' }
  /** What a message of this bridge says; null for any other object. */
  readMessage(o: Guarding): Message | null {
    const v = this.datum(o)
    if (v?.name !== 'Message') return null
    const m = asRecord(v.payload)
    return { to: fixedBytes(expectTag(m.to, 'bytes').value), amount: bytesToU256(expectTag(m.amount, 'bytes').value) }
  }
  /** How much an object of the reserve holds; 0 for any other object. */
  reserveIn(o: Guarding & Pick<VersionedObject, 'resources'>): bigint {
    if (this.datum(o)?.name !== 'Reserve') return 0n
    return o.resources.reduce((n, r) => n + (equalBytes(r.resourceId, this.terms.home.resourceId) && !isUnits(r) ? r.amount : 0n), 0n)
  }
  private expect(x: ObjectImport): Message {
    const m = this.readMessage(x.object)
    if (!m) throw new TypeError('bridge: not a message of it: ' + toHex(x.object.objectId))
    return m
  }
  private datum(o: Guarding) {
    const g = o.ownership
    if (g.kind !== 'ownedByPredicate' || !g.checkOnInit || !equalBytes(g.predicateRef[1], this.guard.ref[1])) return null
    try {
      const [name, payload] = expectTag(decodeLedgerCbor(o.datum), 'array').items
      return { name: expectTag(name, 'text').value, payload: payload! }
    } catch { return null }
  }
}
