import {
  asRecord, bytesToU256, decodeLedgerCbor, equalBytes, expectTag, fixedBytes, importId, isUnits, sha256, u256ToBytes, utf8,
  type CborVal, type LedgerImport, type ObjectRef, type ResourceDescriptor, type ResourceEntry, type VersionedObject,
} from '@chronolog-ledger/core'
import { Bytes32Ty, option, recordTy, U256Ty, U64Ty, UnitTy, variantTy, type Program } from '@chronolog-ledger/crl-ref'
import { accountOf, credit, newCommandId } from './accounts.js'
import { asset } from './assets.js'
import { none, wire, type Guarding } from './codec.js'
import {
  and, held, id, no, noneOf, not, objectImportId, or, paysTo, predicate, recordOf, reject, rules, signedBy, someOf, tx, u256, u64, when, yes, type Term,
} from './dsl.js'
import type { IntentPlan, NewOutput } from './intent.js'

/**
 * An asset of one ledger used on another, such as a public ledger's money on a private one (an L2).
 * At `home`, where the asset is issued, a vault object keeps in its account what people deposit; a
 * deposit leaves a message saying how much and for whom. On the `away` ledger that message, imported
 * with its proof, mints as much of a claim. Burning claims leaves an exit message there, and
 * importing that at home pays out of the vault. Claims that circulate away are thus never more than
 * the vault holds, and a vault never holds more than its `limit`. Anyone may carry a message; it pays
 * only whom it names, once. Deposits and payouts only read the vault, so they do not wait for each other.
 *
 * Each side believes the committee the other's terms name, or with `trust: null` whichever its own
 * log's authority configured. A committee that signs a false state can take what is in the vaults that
 * trust it, and nothing else.
 *
 * The way out. When the away ledger goes silent, whoever has a claim there, or made a deposit, can
 * start closing the vault with the last state they know. For `waitMs` anyone may show a later one. A
 * state from after closing began shows the ledger is alive and opens the vault again; without one, the
 * state shown last is final. Then the owners of claims in it are paid, so are the exits it holds, and
 * deposits it had not minted go back. Nobody needs the other ledger for that, only a copy of its last
 * signed state. What this asks for:
 * - someone who keeps that state must look at home once every `waitMs`, or an outdated one can win;
 * - claims held by contracts away, not by people, cannot be taken out this way;
 * - a vault keeps its committee for good, so a new committee needs a new vault.
 */
export interface Side { readonly logId: Uint8Array; readonly domainId: string }
/** Where claims are issued, by whom and under what name. The issuer has no power over their supply. */
export interface AwaySide extends Side { readonly issuer: Uint8Array; readonly name: string; readonly decimals?: number }
export interface BridgeTerms {
  /** The asset, the ledger it is issued on, and the vault there. Amounts only, no units. */
  readonly home: Side & { readonly resourceId: Uint8Array; readonly vault: Uint8Array }
  readonly away: AwaySide
  /** The hash of the committee the away ledger believes about home; null for any its authority configured. */
  readonly trust: Uint8Array | null
}
/** A signed state of the away ledger. */
export interface ShownState { readonly root: Uint8Array; readonly throughMs: bigint }
export interface VaultTerms {
  /** The asset the vault keeps, and the claim on it that the away ledger issues. */
  readonly resourceId: Uint8Array
  readonly claim: Uint8Array
  readonly away: { readonly logId: Uint8Array; readonly domainIdHash: Uint8Array }
  /** The hash of the committee the vault believes about the away ledger; null for any the home log's authority configured. */
  readonly trust: Uint8Array | null
  readonly limit: bigint
  readonly waitMs: bigint
  /** Null while open. `state` is the latest shown, null when none was. */
  readonly closing: { readonly sinceMs: bigint; readonly state: ShownState | null } | null
}
export type Message =
  | { readonly kind: 'deposit'; readonly vault: Uint8Array; readonly from: Uint8Array; readonly to: Uint8Array; readonly amount: bigint }
  | { readonly kind: 'exit'; readonly vault: Uint8Array; readonly claim: Uint8Array; readonly to: Uint8Array; readonly amount: bigint }
export const BRIDGE_ERRORS: Readonly<Record<number, string>> = {
  1501: 'bridge:wrong_action', 1502: 'bridge:wrong_ledger', 1503: 'bridge:malformed', 1504: 'bridge:one_message', 1505: 'bridge:unbacked',
  1506: 'bridge:no_message', 1507: 'bridge:wrong_amount', 1508: 'bridge:wrong_payout', 1509: 'bridge:not_open', 1510: 'bridge:not_closed', 1511: 'bridge:bad_closing' }
/** How far the time closing began may be from that of the transition that begins it. */
export const CLOSING_SLACK_MS = 600_000n

const DepositTy = recordTy({ amount: U256Ty, from: Bytes32Ty, to: Bytes32Ty, vault: Bytes32Ty })
const ExitTy = recordTy({ amount: U256Ty, claim: Bytes32Ty, to: Bytes32Ty, vault: Bytes32Ty })
const StateTy = recordTy({ root: Bytes32Ty, throughMs: U64Ty })
const ClosingTy = recordTy({ sinceMs: U64Ty, state: option(StateTy) })
const VaultTy = recordTy({ asset: Bytes32Ty, awayDomain: Bytes32Ty, awayLog: Bytes32Ty, claim: Bytes32Ty, closing: option(ClosingTy), limit: U256Ty,
  trust: option(Bytes32Ty), waitMs: U64Ty })
export const BridgeDatumTy = variantTy({ Deposit: DepositTy, Exit: ExitTy, Vault: VaultTy })
const VAULT_FIELDS = ['asset', 'awayDomain', 'awayLog', 'claim', 'limit', 'trust', 'waitMs'] as const

const zero = u256(0n), none64 = u64(0n), one = u64(1n)
/** Whether the bridge guards an object and judged its creation: only then does its datum mean anything. */
const guardedIn = (o: Term, guard: Term) => o.get('ownership').cases({ OwnedByPredicate: g => and(g.get('predicateRef').eq(guard), g.get('checkOnInit')) }, no)
const says = (o: Term, kind: 'Deposit' | 'Exit' | 'Vault', guard: Term, test: (x: Term) => Term) =>
  and(guardedIn(o, guard), o.get('datumBytes').decode(BridgeDatumTy).has(d => d.cases({ [kind]: test }, no)))
const total = (xs: Term, of: (x: Term) => Term) => xs.fold(zero, (x, n) => n.add(of(x)).match(n, sum => sum))
const count = (xs: Term, test: (x: Term) => Term) => xs.fold(none64, (x, n) => when(test(x), n.add(one).match(n, m => m), n))
const bare = (o: Term) => and(o.get('resources').length().eq(none64), not(o.get('hasCapability')))
const change = (direction: 'Mint' | 'Burn', resource: Term) => total(tx.deltas, d => when(
  and(d.get('entry').get('resourceId').eq(resource), d.get('direction').cases({ [direction]: () => yes }, no)), d.get('entry').get('amount'), zero))
const paidTo = (to: Term, resource: Term) => total(tx.outputs, o => when(paysTo(o, to), held(o, resource), zero))
/** The transition's one import, for this very predicate to act on. */
const theImport = (test: (x: Term) => Term) => and(tx.imports.length().eq(one), tx.imports.at(none64).has(x => and(x.get('target').eq(tx.target), test(x))))
const believed = (x: Term, trust: Term) => trust.match(x.get('configured'), c => x.get('committee').eq(c))
const objectIn = (x: Term, test: (o: Term) => Term) => x.get('row').cases({ Object: test }, no)
const stateOf = (x: Term) => recordOf(StateTy, { root: x.get('stateRoot'), throughMs: x.get('throughMs') })
const fromAway = (x: Term, v: Term) => and(x.get('sourceLogId').eq(v.get('awayLog')), x.get('sourceDomainIdHash').eq(v.get('awayDomain')), believed(x, v.get('trust')))

/** A message is true when it is made: as much was paid into an open vault, or as much of the claim was burned. */
const deposited = (m: Term) => rules([tx.refs.any(r => and(r.get('objectId').eq(m.get('vault')), says(r, 'Vault', tx.self, v => v.get('closing').isNone()))), 1509],
  [tx.refs.any(r => and(r.get('objectId').eq(m.get('vault')), says(r, 'Vault', tx.self, v => tx.accounts.any(a => and(a.get('object').is(m.get('vault')),
    a.get('resourceId').eq(v.get('asset')), a.get('takenOut').eq(zero), a.get('paidIn').eq(m.get('amount')),
    a.get('balance').add(m.get('amount')).has(n => n.le(v.get('limit')))))))), 1505])
const burned = (m: Term) => rules([and(change('Mint', m.get('claim')).eq(zero), change('Burn', m.get('claim')).eq(m.get('amount'))), 1505])
const announced = (o: Term, m: Term, truth: Term) => when(
  not(and(bare(o), zero.lt(m.get('amount')), o.get('identity').cases({ Fresh: () => yes }, no))), reject(1503),
  when(count(tx.outputs, x => guardedIn(x, tx.self)).eq(one), truth, reject(1504)))
/** A vault is opened open; what one becomes later is for the vault it was to judge. */
const opened = (o: Term, v: Term) => rules([and(bare(o), zero.lt(v.get('limit')), or(
  and(o.get('identity').cases({ Fresh: () => yes }, no), v.get('closing').isNone()),
  o.get('identity').cases({ Successor: i => tx.inputs.at(i).has(p => says(p, 'Vault', tx.self, () => yes)) }, no))), 1503])

const before = (v: Term, c: Term) => c.get('sinceMs').add(v.get('waitMs')).match(yes, end => tx.now.lt(end))
/** Someone with a claim in the state they show, or, showing none, who made a deposit. */
const mayClose = (v: Term, vault: Term, c: Term) => c.get('state').match(
  and(tx.imports.length().eq(none64), tx.refs.any(r => says(r, 'Deposit', tx.self, m => and(m.get('vault').eq(vault), signedBy(m.get('from')))))),
  s => theImport(x => and(fromAway(x, v), s.eq(stateOf(x)), x.get('row').cases({ Account: a => and(a.get('resourceId').eq(v.get('claim')), signedBy(a.get('owner'))) }, no))))
const near = (at: Term) => and(at.add(u64(CLOSING_SLACK_MS)).has(t => tx.now.le(t)), tx.now.add(u64(CLOSING_SLACK_MS)).has(t => at.le(t)))
/** A later state while there is time: from before closing began it takes the place of the last one shown, from after that it opens the vault. */
const shown = (v: Term, was: Term, becomes: Term) => and(before(v, was), theImport(x => and(fromAway(x, v),
  was.get('state').match(yes, s => s.get('throughMs').lt(x.get('throughMs'))),
  becomes.eq(when(was.get('sinceMs').le(x.get('throughMs')), noneOf(ClosingTy),
    someOf(recordOf(ClosingTy, { sinceMs: was.get('sinceMs'), state: someOf(stateOf(x)) })))))))
const moves = (i: Term, v: Term) => rules([tx.inputs.at(i).has(own => tx.outputs.any(o => and(
  o.get('identity').cases({ Successor: j => j.eq(i) }, no), o.get('ownership').eq(own.get('ownership')),
  o.get('datumBytes').decode(BridgeDatumTy).has(d => d.cases({ Vault: w => and(
    ...VAULT_FIELDS.map(k => w.get(k).eq(v.get(k))),
    v.get('closing').match(w.get('closing').has(c => and(near(c.get('sinceMs')), mayClose(v, own.get('objectId'), c))), was => shown(v, was, w.get('closing')))) }, no))))), 1511])

/** What a transition that takes money out of the vault must look like, whoever it pays: it does nothing else. */
const pays = (v: Term, vault: Term, a: Term) => {
  const inputs = tx.inputs.length(), amount = a.get('takenOut'), noInputs = inputs.eq(none64)
  const exact = (m: Term) => and(m.get('amount').eq(amount), amount.le(paidTo(m.get('to'), v.get('asset'))))
  const exit = (x: Term) => objectIn(x, o => says(o, 'Exit', tx.self, m => and(m.get('vault').eq(vault), m.get('claim').eq(v.get('claim')), exact(m))))
  const claimed = (x: Term) => x.get('row').cases({
    Account: r => and(r.get('resourceId').eq(v.get('claim')), r.get('balance').eq(amount), signedBy(r.get('owner'))),
    Object: o => o.get('ownership').cases({ OwnedByPrincipal: who => and(signedBy(who), held(o, v.get('claim')).eq(amount)) }, no) }, no)
  /** The message of a deposit is used up to pay it back, and the final state shows no claim was minted for it. */
  const returned = (state: Term) => and(inputs.eq(one), tx.inputs.at(none64).has(o => says(o, 'Deposit', tx.self, m => and(m.get('vault').eq(vault), m.get('amount').eq(amount),
    amount.le(paidTo(m.get('from'), v.get('asset'))),
    state.match(tx.imports.length().eq(none64), s => theImport(x => and(fromAway(x, v), s.eq(stateOf(x)), x.get('row').cases({ Unused: u => and(u.get('actor').eq(v.get('claim')),
      u.get('importId').eq(objectImportId(tx.logId, tx.domain, o.get('objectId')))) }, no))))))))
  return rules([and(a.get('resourceId').eq(v.get('asset')), tx.deltas.length().eq(none64),
    tx.accounts.every(x => or(x.get('takenOut').eq(zero), and(x.get('owner').eq(a.get('owner')), x.get('resourceId').eq(a.get('resourceId')))))), 1501],
  [v.get('closing').match(yes, c => not(before(v, c))), 1510],
  [v.get('closing').match(and(noInputs, theImport(x => and(fromAway(x, v), exit(x)))), c => when(noInputs,
    c.get('state').has(s => theImport(x => and(fromAway(x, v), s.eq(stateOf(x)), or(exit(x), claimed(x))))), returned(c.get('state')))), 1508])
}

/** Guards vaults and messages; the same program on every ledger, whatever the terms. */
export const { program: vault, ref: VAULT_REF } = predicate(BridgeDatumTy, UnitTy, d => tx.target.cases({
  Input: i => d.cases({ Vault: v => moves(i, v),
    Deposit: m => rules([tx.accounts.any(a => and(a.get('object').is(m.get('vault')), zero.lt(a.get('takenOut')))), 1501]) }, reject(1501)),
  OutputInit: i => tx.outputs.at(i).match(reject(1501), o => d.cases({ Deposit: m => announced(o, m, deposited(m)), Exit: m => announced(o, m, burned(m)), Vault: v => opened(o, v) })),
  Withdrawal: i => tx.accounts.at(i).match(reject(1501), a => a.get('object').match(reject(1501), own => d.cases({ Vault: v => pays(v, own, a) }, reject(1501)))),
}, reject(1501)))

/** The claim's policy: minted against a deposit into the vault, for whom it names, by a transition that does nothing else; burned only with an exit message. */
function claimPolicy(home: BridgeTerms['home'], away: Side, claim: Uint8Array, trust: Uint8Array | null) {
  const guard = id(VAULT_REF[1]), vaultId = id(home.vault), trusts = trust ? someOf(id(trust)) : noneOf(Bytes32Ty)
  return predicate(UnitTy, UnitTy, () => tx.target.cases({ ResourceDelta: i => tx.deltas.at(i).match(reject(1501), d => {
    const amount = d.get('entry').get('amount')
    const deposit = (test: (m: Term) => Term) => theImport(x => and(x.get('sourceLogId').eq(id(home.logId)), x.get('sourceDomainIdHash').eq(id(sha256(utf8(home.domainId)))),
      believed(x, trusts), objectIn(x, o => says(o, 'Deposit', guard, m => and(m.get('vault').eq(vaultId), test(m))))))
    return when(not(and(tx.logId.eq(id(away.logId)), tx.domain.eq(id(sha256(utf8(away.domainId)))), tx.deltas.length().eq(one))), reject(1502), d.get('direction').cases({
      Mint: () => rules([deposit(() => yes), 1506], [deposit(m => m.get('amount').eq(amount)), 1507],
        [and(tx.inputs.length().eq(none64), tx.accounts.every(a => a.get('takenOut').eq(zero)), deposit(m => amount.le(paidTo(m.get('to'), id(claim))))), 1508]),
      Burn: () => rules([and(tx.imports.length().eq(none64), tx.outputs.any(o => says(o, 'Exit', guard, m =>
        and(m.get('vault').eq(vaultId), m.get('claim').eq(id(claim)), m.get('amount').eq(amount))))), 1506]) }))
  }) }, reject(1501)))
}

const UNIT = wire({ _unit: true })
const guarded = { kind: 'ownedByPredicate' as const, predicateRef: VAULT_REF, paramsDigest: none, checkOnInit: true }
const optional = (x: unknown) => x === null ? null : [1, x]
const vaultDatum = (v: VaultTerms) => wire(['Vault', { asset: v.resourceId, awayDomain: v.away.domainIdHash, awayLog: v.away.logId, claim: v.claim,
  closing: optional(v.closing && { sinceMs: v.closing.sinceMs, state: optional(v.closing.state) }), limit: u256ToBytes(v.limit), trust: optional(v.trust), waitMs: v.waitMs }])
const messageDatum = ({ kind, amount, ...m }: Message) => wire([kind === 'deposit' ? 'Deposit' : 'Exit', { ...m, amount: u256ToBytes(amount) }])
const message = (m: Message): NewOutput => ({ ownership: guarded, datum: messageDatum(m), redeemer: UNIT })

function readDatum(o: Guarding): { name: string; fields: Record<string, CborVal> } | null {
  const g = o.ownership
  if (g.kind !== 'ownedByPredicate' || !g.checkOnInit || !equalBytes(g.predicateRef[1], VAULT_REF[1])) return null
  try {
    const [name, payload] = expectTag(decodeLedgerCbor(o.datum), 'array').items
    return { name: expectTag(name, 'text').value, fields: asRecord(payload!) }
  } catch { return null }
}
const id32 = (f: Record<string, CborVal>, k: string) => fixedBytes(expectTag(f[k], 'bytes').value), int = (f: Record<string, CborVal>, k: string) => expectTag(f[k], 'uint').value
const amountOf = (f: Record<string, CborVal>, k: string) => bytesToU256(expectTag(f[k], 'bytes').value)
const optionOf = <T>(v: CborVal | undefined, read: (x: CborVal) => T): T | null => v?.tag === 'null' ? null : read(expectTag(v, 'array').items[1]!)
/** The terms of a vault; null for any other object. What is in it is the balance of its account. */
export function readVault(o: Guarding): VaultTerms | null {
  const d = readDatum(o)
  if (d?.name !== 'Vault') return null
  const f = d.fields
  return { resourceId: id32(f, 'asset'), claim: id32(f, 'claim'), away: { logId: id32(f, 'awayLog'), domainIdHash: id32(f, 'awayDomain') },
    trust: optionOf(f.trust, x => fixedBytes(expectTag(x, 'bytes').value)), limit: amountOf(f, 'limit'), waitMs: int(f, 'waitMs'),
    closing: optionOf(f.closing, x => ({ sinceMs: int(asRecord(x), 'sinceMs'), state: optionOf(asRecord(x).state, s => ({ root: id32(asRecord(s), 'root'), throughMs: int(asRecord(s), 'throughMs') })) })) }
}
/** What a message says; null for any other object. */
export function readMessage(o: Guarding): Message | null {
  const d = readDatum(o)
  if (!d || d.name === 'Vault') return null
  const f = d.fields, base = { vault: id32(f, 'vault'), to: id32(f, 'to'), amount: amountOf(f, 'amount') }
  return d.name === 'Deposit' ? { kind: 'deposit', ...base, from: id32(f, 'from') } : { kind: 'exit', ...base, claim: id32(f, 'claim') }
}

const claimAsset = (away: AwaySide): ResourceDescriptor =>
  asset({ ...away, authorityCutMs: 0n }, away.issuer, { name: away.name, ...(away.decimals === undefined ? {} : { decimals: away.decimals }) })
/**
 * Open a vault at home, for claims on a ledger that need not exist yet: only its log's id has to be
 * known. Output 0 is the vault; its id goes into the `Bridge` that ledger is then bound with. A
 * deposit is only as good as that ledger's genesis, so depositors check it has the bridge's policy.
 */
export function openVault(t: { resourceId: Uint8Array; away: AwaySide; trust: Uint8Array | null; limit: bigint; waitMs: bigint }, by: Uint8Array, commandId = newCommandId()): IntentPlan {
  const terms: VaultTerms = { resourceId: t.resourceId, claim: claimAsset(t.away).resourceId, away: { logId: t.away.logId, domainIdHash: sha256(utf8(t.away.domainId)) },
    trust: t.trust, limit: t.limit, waitMs: t.waitMs, closing: null }
  return { signers: [by], commandId, outputs: [{ ownership: guarded, datum: vaultDatum(terms), redeemer: UNIT }] }
}
const termsOf = (o: Guarding): VaultTerms => {
  const terms = readVault(o)
  if (!terms) throw new TypeError('bridge: not a vault')
  return terms
}
const draw = (object: VersionedObject, terms: VaultTerms, amount: bigint) => ({ principalId: accountOf(object), resourceId: terms.resourceId, amount, redeemer: UNIT })
const forAccount = (object: VersionedObject, terms: VaultTerms) => ({ withdraw: accountOf(object), resourceId: terms.resourceId })
const next = (object: VersionedObject, terms: VaultTerms, more: Partial<IntentPlan>, signers: readonly Uint8Array[]): IntentPlan => ({ signers, ...more,
  inputs: [{ object, redeemer: UNIT }], outputs: [{ ownership: object.ownership, datum: vaultDatum(terms), successorOf: object, redeemer: UNIT }] })

/** Pay what an exit message of the away ledger announces, out of the vault, to whom it names. `by` only carries it. */
export function payExit(object: VersionedObject, x: LedgerImport, by: Uint8Array): IntentPlan {
  const terms = termsOf(object), m = x.row.kind === 'object' ? readMessage(x.row.object) : null
  if (m?.kind !== 'exit') throw new TypeError('bridge: not an exit')
  return { signers: [by], refs: [object], withdrawals: [draw(object, terms, m.amount)], imports: [{ from: x, to: forAccount(object, terms) }],
    outputs: [credit(m.to, { resourceId: terms.resourceId, amount: m.amount })] }
}
/** Start closing: `by` holds a claim that `shows` proves (`proveBalance`), or made the deposit of a message when no state was ever signed. */
export function startClosing(object: VersionedObject, shows: LedgerImport | { deposit: ObjectRef }, by: Uint8Array, nowMs: bigint): IntentPlan {
  const closing = (state: ShownState | null) => ({ ...termsOf(object), closing: { sinceMs: nowMs, state } })
  return 'deposit' in shows ? next(object, closing(null), { refs: [shows.deposit] }, [by])
    : next(object, closing(shownBy(shows)), { imports: [{ from: shows, to: object }] }, [by])
}
const shownBy = ({ attestation: a }: LedgerImport): ShownState => ({ root: a.domainStateRoot, throughMs: a.executedThroughMs })
/** Show a later state of the away ledger while a vault is closing, by anything proven from it (`proveRow`). */
export function showState(object: VersionedObject, x: LedgerImport, by: Uint8Array): IntentPlan {
  const terms = termsOf(object), state = shownBy(x)
  if (!terms.closing) throw new TypeError('bridge: not closing')
  return next(object, { ...terms, closing: state.throughMs >= terms.closing.sinceMs ? null : { ...terms.closing, state } }, { imports: [{ from: x, to: object }] }, [by])
}
/** From a closed vault: take what `owner` holds of the claim in its final state, in an account or an object. */
export function takeClaim(object: VersionedObject, x: LedgerImport, owner: Uint8Array): IntentPlan {
  const terms = termsOf(object), { row } = x
  const amount = row.kind === 'account' ? row.balance : row.kind === 'object' ? claims(row.object.resources, terms.claim) : 0n
  return { signers: [owner], refs: [object], withdrawals: [draw(object, terms, amount)], imports: [{ from: x, to: forAccount(object, terms) }],
    outputs: [credit(owner, { resourceId: terms.resourceId, amount })] }
}
const claims = (resources: readonly ResourceEntry[], claim: Uint8Array) => resources.reduce((n, r) => n + (equalBytes(r.resourceId, claim) && !isUnits(r) ? r.amount : 0n), 0n)
/** From a closed vault: return a deposit that its final state had not minted, as `proof` shows (`unminted`); null when no state was ever shown. */
export function returnDeposit(object: VersionedObject, deposit: VersionedObject, proof: LedgerImport | null, by: Uint8Array): IntentPlan {
  const terms = termsOf(object), m = readMessage(deposit)
  if (m?.kind !== 'deposit') throw new TypeError('bridge: not a deposit')
  return { signers: [by], refs: [object], inputs: [{ object: deposit, redeemer: UNIT }], withdrawals: [draw(object, terms, m.amount)],
    imports: proof ? [{ from: proof, to: forAccount(object, terms) }] : [], outputs: [credit(m.from, { resourceId: terms.resourceId, amount: m.amount })] }
}

/** What the away ledger needs of one bridge, from its terms alone: everyone who knows them gets the same policy and the same claim. */
export class Bridge {
  /** Decides the claim's supply; the away ledger must know it, and `vault`. */
  readonly policy: { readonly program: Program; readonly ref: readonly ['cas', Uint8Array] }
  /** The claim, to define on the away ledger. */
  readonly claim: ResourceDescriptor
  constructor(readonly terms: BridgeTerms) {
    const { home, away, trust } = terms
    if (equalBytes(home.logId, away.logId) && home.domainId === away.domainId) throw new TypeError('bridge: one ledger')
    const base = claimAsset(away)
    this.policy = claimPolicy(home, away, base.resourceId, trust)
    this.claim = { ...base, supplyPolicy: 'predicate-controlled', policyPredicateRef: this.policy.ref }
  }
  /** Whether a vault is this bridge's: its object, what it keeps, and whose claims it answers for. */
  matches(object: VersionedObject): boolean {
    const v = readVault(object), { home, away } = this.terms
    return v !== null && equalBytes(object.objectId, home.vault) && equalBytes(v.resourceId, home.resourceId) && equalBytes(v.claim, this.claim.resourceId) &&
      equalBytes(v.away.logId, away.logId) && equalBytes(v.away.domainIdHash, sha256(utf8(away.domainId)))
  }
  /** At home: pay from an account into the vault, for `to` on the other ledger. Output 0 is the message to import there. */
  deposit(object: VersionedObject, p: { from: Uint8Array; to: Uint8Array; amount: bigint }, commandId = newCommandId()): IntentPlan {
    if (!this.matches(object)) throw new TypeError('bridge: another vault')
    const { resourceId } = this.terms.home
    return { signers: [p.from], commandId, refs: [object], withdrawals: [{ principalId: p.from, resourceId, amount: p.amount }],
      outputs: [message({ kind: 'deposit', vault: object.objectId, ...p }), credit(accountOf(object), { resourceId, amount: p.amount })] }
  }
  /** Away: mint what a deposit announces, into the account of whom it names. `by` only carries it. */
  receive(x: LedgerImport, by: Uint8Array): IntentPlan {
    const m = x.row.kind === 'object' ? readMessage(x.row.object) : null
    if (m?.kind !== 'deposit') throw new TypeError('bridge: not a deposit')
    const entry: ResourceEntry = { resourceId: this.claim.resourceId, amount: m.amount }
    return { signers: [by], imports: [{ from: x, to: { delta: 0 } }], deltas: [{ entry, direction: 'mint', capability: null, redeemer: UNIT }], outputs: [credit(m.to, entry)] }
  }
  /** Away: burn claims from an account, for `to` to be paid at home. Output 0 is the message to import there (`payExit`). */
  exit(p: { from: Uint8Array; to: Uint8Array; amount: bigint }, commandId = newCommandId()): IntentPlan {
    const claim = this.claim.resourceId
    return { signers: [p.from], commandId, withdrawals: [{ principalId: p.from, resourceId: claim, amount: p.amount }],
      deltas: [{ entry: { resourceId: claim, amount: p.amount }, direction: 'burn', capability: null, redeemer: UNIT }],
      outputs: [message({ kind: 'exit', vault: this.terms.home.vault, claim, to: p.to, amount: p.amount })] }
  }
  /** The row that is missing from the away ledger's state while a deposit is not minted there. Prove it with `proveRow` for `returnDeposit`. */
  unminted(deposit: ObjectRef & Partial<VersionedObject>) {
    const { home } = this.terms
    return { kind: 'unused' as const, actor: this.claim.resourceId, importId: importId(home.logId, home.domainId, { kind: 'object', object: deposit as VersionedObject }, 0n) }
  }
}
