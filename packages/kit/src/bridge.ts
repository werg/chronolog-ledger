import {
  asRecord, equalBytes, expectTag, fixedBytes, importId, isUnits, prefixedHash, sha256, u256ToBytes, utf8,
  type CborVal, type LedgerImport, type ObjectRef, type ResourceDescriptor, type ResourceEntry, type VersionedObject,
} from '@chronolog-ledger/core'
import { Bytes32Ty, option, recordTy, U256Ty, U64Ty, UnitTy, variantTy, type Program, type Ty } from '@chronolog-ledger/crl-ref'
import { accountOf, credit, newCommandId } from './accounts.js'
import { asset } from './assets.js'
import { amountOf, id32, int, judgedBy, none, optional, optionOf, readJudged, UNIT, wire, type Guarding } from './codec.js'
import {
  and, held, id, no, noneOf, not, objectImportId, or, paysTo, predicate, recordOf, reject, rules, settlesNothing, signedBy, someOf, tx, u256, u64, when, yes, type Term,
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
 * Each side keeps what it knows of the other ledger (`Peer`): at home in the vault, away in an object
 * of its own. That names the one committee it believes, or with `trust: null` whichever its own log's
 * authority configured. A committee that signs a false state can take what is in the vaults that trust
 * it, and nothing else.
 *
 * A committee is followed by another when an administrator of its log announces that
 * (`announceHandover`) and the committee signs a state that holds the announcement. Anyone carries
 * the proof to each contract that knows the ledger (`followHandover`). From then on that contract
 * believes the new committee, and of the old one's word it keeps a single state, the one that held the
 * announcement (`base`). So nothing else the old committee ever signed or will sign counts, even with
 * its keys leaked: exits it had proven are proven again, from that state or by the new committee, and
 * none is paid twice. Announcements are numbered, so one that was passed over cannot be used later.
 * If the new committee never signs anything, `base` is what the way out goes by.
 * - The old committee should sign nothing after the state with the announcement, and it is believed
 *   until that is carried over: do so at once.
 *
 * The way out. When the away ledger goes silent, whoever has a claim there, or made a deposit, can
 * start closing the vault with the last state they know. For `waitMs` anyone may show a later one. A
 * state from after closing began shows the ledger is alive and opens the vault again; without one, the
 * state shown last is final. A handover meanwhile shows its own state. Then the owners of claims in it are paid, so are the exits it holds, and
 * deposits it had not minted go back. Nobody needs the other ledger for that, only a copy of its last
 * signed state. What this asks for:
 * - someone who keeps that state must look at home once every `waitMs`, or an outdated one can win;
 * - claims held by contracts away, not by people, cannot be taken out this way;
 * - it is for a ledger that stopped. A committee that goes on signing can keep the vault open while it
 *   leaves someone's exit out.
 */
export interface Side { readonly logId: Uint8Array; readonly domainId: string }
/** Where claims are issued, by whom and under what name. The issuer has no power over their supply. */
export interface AwaySide extends Side { readonly issuer: Uint8Array; readonly name: string; readonly decimals?: number }
export interface BridgeTerms {
  /** The asset, the ledger it is issued on, and the vault there. Amounts only, no units. */
  readonly home: Side & { readonly resourceId: Uint8Array; readonly vault: Uint8Array }
  readonly away: AwaySide
  /** The hash of the committee the away ledger believes about home at first; null for any its authority configured. */
  readonly trust: Uint8Array | null
  /** How many handovers led to that committee; 0 when left out. */
  readonly era?: bigint
}
/** A signed state of another ledger. */
export interface ShownState { readonly root: Uint8Array; readonly throughMs: bigint }
/** What a contract knows of another ledger. */
export interface Peer {
  readonly logId: Uint8Array
  readonly domainIdHash: Uint8Array
  /** The hash of the committee it believes; null for any this log's authority configured, which then no handover changes. */
  readonly trust: Uint8Array | null
  /** How many handovers led to that committee: the number of the next one. */
  readonly era: bigint
  /** The state that announced the last handover; null before the first. The committee is believed about later states only. */
  readonly base: ShownState | null
}
export interface VaultTerms {
  /** The asset the vault keeps, and the claim on it that the away ledger issues. */
  readonly resourceId: Uint8Array
  readonly claim: Uint8Array
  readonly away: Peer
  readonly limit: bigint
  readonly waitMs: bigint
  /** Null while open. `state` is the latest shown, null when none was. */
  readonly closing: { readonly sinceMs: bigint; readonly state: ShownState | null } | null
}
export type Message =
  | { readonly kind: 'deposit'; readonly vault: Uint8Array; readonly from: Uint8Array; readonly to: Uint8Array; readonly amount: bigint }
  | { readonly kind: 'exit'; readonly vault: Uint8Array; readonly claim: Uint8Array; readonly to: Uint8Array; readonly amount: bigint }
  /** This ledger's committee `from` is followed by `to`, both hashes: handover number `era`, counted from 0. */
  | { readonly kind: 'handover'; readonly era: bigint; readonly from: Uint8Array; readonly to: Uint8Array }
export const BRIDGE_ERRORS: Readonly<Record<number, string>> = {
  1501: 'bridge:wrong_action', 1502: 'bridge:wrong_ledger', 1503: 'bridge:malformed', 1504: 'bridge:one_message', 1505: 'bridge:unbacked',
  1506: 'bridge:no_message', 1507: 'bridge:wrong_amount', 1508: 'bridge:wrong_payout', 1509: 'bridge:not_open', 1510: 'bridge:not_closed', 1511: 'bridge:bad_change', 1512: 'bridge:not_administrator' }
/** How far the time closing began may be from that of the transition that begins it. */
export const CLOSING_SLACK_MS = 600_000n
/** Who announces a handover: a role of the log's own authority, which can bind the ledger anew anyway. The binding must name it (`LedgerProgramConfig.roles`). */
export const HANDOVER_ROLE = 'administrator'

const DepositTy = recordTy({ amount: U256Ty, from: Bytes32Ty, to: Bytes32Ty, vault: Bytes32Ty })
const ExitTy = recordTy({ amount: U256Ty, claim: Bytes32Ty, to: Bytes32Ty, vault: Bytes32Ty })
const HandoverTy = recordTy({ era: U64Ty, from: Bytes32Ty, to: Bytes32Ty })
const StateTy = recordTy({ root: Bytes32Ty, throughMs: U64Ty })
const PeerTy = recordTy({ base: option(StateTy), domain: Bytes32Ty, era: U64Ty, log: Bytes32Ty, trust: option(Bytes32Ty) })
const ClosingTy = recordTy({ sinceMs: U64Ty, state: option(StateTy) })
const VaultTy = recordTy({ asset: Bytes32Ty, away: PeerTy, claim: Bytes32Ty, closing: option(ClosingTy), limit: U256Ty, waitMs: U64Ty })
export const BridgeDatumTy = variantTy({ Deposit: DepositTy, Exit: ExitTy, Handover: HandoverTy, Peer: PeerTy, Vault: VaultTy })

const zero = u256(0n), none64 = u64(0n), one = u64(1n)
/** Whether the bridge guards an object and judged its creation: only then does its datum mean anything. */
const guardedIn = (o: Term, guard: Term) => o.get('ownership').cases({ OwnedByPredicate: g => and(g.get('predicateRef').eq(guard), g.get('checkOnInit')) }, no)
const says = (o: Term, kind: 'Deposit' | 'Exit' | 'Handover' | 'Peer' | 'Vault', guard: Term, test: (x: Term) => Term) =>
  and(guardedIn(o, guard), o.get('datumBytes').decode(BridgeDatumTy).has(d => d.cases({ [kind]: test }, no)))
const total = (xs: Term, of: (x: Term) => Term) => xs.fold(zero, (x, n) => n.add(of(x)).match(n, sum => sum))
const count = (xs: Term, test: (x: Term) => Term) => xs.fold(none64, (x, n) => when(test(x), n.add(one).match(n, m => m), n))
const bare = (o: Term) => and(o.get('resources').length().eq(none64), not(o.get('hasCapability')))
const change = (direction: 'Mint' | 'Burn', resource: Term) => total(tx.deltas, d => when(
  and(d.get('entry').get('resourceId').eq(resource), d.get('direction').cases({ [direction]: () => yes }, no)), d.get('entry').get('amount'), zero))
const paidTo = (to: Term, resource: Term) => total(tx.outputs, o => when(paysTo(o, to), held(o, resource), zero))
/** The transition's one import, for this very predicate to act on. */
const theImport = (test: (x: Term) => Term) => and(tx.imports.length().eq(one), tx.imports.at(none64).has(x => and(x.get('target').eq(tx.target), test(x))))
const objectIn = (x: Term, test: (o: Term) => Term) => x.get('row').cases({ Object: test }, no)
const stateOf = (x: Term) => recordOf(StateTy, { root: x.get('stateRoot'), throughMs: x.get('throughMs') })
/** An import from the ledger `p` tells of, whoever signed it. */
const source = (x: Term, p: Term) => and(x.get('sourceLogId').eq(p.get('log')), x.get('sourceDomainIdHash').eq(p.get('domain')))
/** From exactly the state `s`. Its root says all that is in it, so once a contract has noted a state, who signed the proof is no matter. */
const from = (x: Term, p: Term, s: Term) => and(source(x, p), s.eq(stateOf(x)))
/** What counts about another ledger: what the committee believed now signed after `base`, and `base` itself. */
const known = (x: Term, p: Term) => and(source(x, p), or(p.get('base').is(stateOf(x)), and(
  p.get('trust').match(x.get('configured'), c => x.get('committee').eq(c)), p.get('base').match(yes, s => s.get('throughMs').lt(x.get('throughMs'))))))
/** `x` holds the next handover, signed by the committee that hands over, and `q` is `p` after it. */
const handedOver = (x: Term, p: Term, q: Term) => and(known(x, p), p.get('trust').is(x.get('committee')), objectIn(x, o => says(o, 'Handover', tx.self, m => and(
  m.get('era').eq(p.get('era')), m.get('from').eq(x.get('committee')), p.get('era').add(one).has(era => q.eq(recordOf(PeerTy,
    { base: someOf(stateOf(x)), domain: p.get('domain'), era, log: p.get('log'), trust: someOf(m.get('to')) })))))))

/** A message is true when it is made: as much was paid into an open vault, or as much of the claim was burned. */
const deposited = (m: Term) => rules([tx.refs.any(r => and(r.get('objectId').eq(m.get('vault')), says(r, 'Vault', tx.self, v => v.get('closing').isNone()))), 1509],
  [and(settlesNothing, tx.refs.any(r => and(r.get('objectId').eq(m.get('vault')), says(r, 'Vault', tx.self, v => tx.accounts.any(a => and(a.get('object').is(m.get('vault')),
    a.get('resourceId').eq(v.get('asset')), a.get('takenOut').eq(zero), a.get('paidIn').eq(m.get('amount')),
    a.get('balance').add(m.get('amount')).has(n => n.le(v.get('limit'))))))))), 1505])
/** Whoever may bind this ledger anew says who signs for it next. Its committee signs the state with that in it, or it is worth nothing elsewhere. */
const announcedBy = rules([tx.signers.any(who => tx.hasRole(who, HANDOVER_ROLE)), 1512])
const burned = (m: Term) => rules([and(change('Mint', m.get('claim')).eq(zero), change('Burn', m.get('claim')).eq(m.get('amount'))), 1505])
const announced = (o: Term, sound: Term, truth: Term) => when(
  not(and(bare(o), sound, o.get('identity').cases({ Fresh: () => yes }, no))), reject(1503),
  when(count(tx.outputs, x => guardedIn(x, tx.self)).eq(one), truth, reject(1504)))
/** A vault is opened open, with no state of the other ledger noted. What a vault or peer becomes later is for the one it was to judge. */
const opened = (o: Term, v: Term) => rules([and(bare(o), zero.lt(v.get('limit')), or(
  and(o.get('identity').cases({ Fresh: () => yes }, no), v.get('closing').isNone(), v.get('away').get('base').isNone()), goesOn(o, 'Vault'))), 1503])
const goesOn = (o: Term, kind: 'Peer' | 'Vault') => o.get('identity').cases({ Successor: i => tx.inputs.at(i).has(p => says(p, kind, tx.self, () => yes)) }, no)

const before = (v: Term, c: Term) => c.get('sinceMs').add(v.get('waitMs')).match(yes, end => tx.now.lt(end))
/** Someone with a claim in the state they show, or someone who made a deposit and shows no more than the vault has noted. */
const mayClose = (v: Term, vault: Term, c: Term) => or(
  and(tx.imports.length().eq(none64), c.get('state').eq(v.get('away').get('base')),
    tx.refs.any(r => says(r, 'Deposit', tx.self, m => and(m.get('vault').eq(vault), signedBy(m.get('from')))))),
  theImport(x => and(known(x, v.get('away')), c.get('state').is(stateOf(x)),
    x.get('row').cases({ Account: a => and(a.get('resourceId').eq(v.get('claim')), signedBy(a.get('owner'))) }, no))))
const near = (at: Term) => and(at.add(u64(CLOSING_SLACK_MS)).has(t => tx.now.le(t)), tx.now.add(u64(CLOSING_SLACK_MS)).has(t => at.le(t)))
const later = (was: Term, x: Term) => was.get('state').match(yes, s => s.get('throughMs').lt(x.get('throughMs')))
/** A later state from before closing began takes the place of the last one shown; one from after that opens the vault. */
const afterShowing = (was: Term, x: Term) => when(and(later(was, x), was.get('sinceMs').le(x.get('throughMs'))), noneOf(ClosingTy),
  someOf(recordOf(ClosingTy, { sinceMs: was.get('sinceMs'), state: someOf(stateOf(x)) })))
const shown = (v: Term, was: Term, becomes: Term) =>
  and(before(v, was), theImport(x => and(known(x, v.get('away')), later(was, x), becomes.eq(afterShowing(was, x)))))
/** A handover, open or closing: then no older a state than the one shown last, and while there is time. */
const follows = (v: Term, w: Term) => theImport(x => and(handedOver(x, v.get('away'), w.get('away')), v.get('closing').match(w.get('closing').isNone(),
  was => and(before(v, was), or(was.get('state').is(stateOf(x)), later(was, x)), w.get('closing').eq(afterShowing(was, x))))))
/** What an object becomes: the same under the same guard, but for what `test` allows. */
const becomes = (i: Term, test: (own: Term, d: Term) => Term) => rules([tx.inputs.at(i).has(own => tx.outputs.any(o => and(
  o.get('identity').cases({ Successor: j => j.eq(i) }, no), o.get('ownership').eq(own.get('ownership')), o.get('datumBytes').decode(BridgeDatumTy).has(d => test(own, d))))), 1511])
const moves = (i: Term, v: Term) => becomes(i, (own, d) => d.cases({ Vault: w => and(
  ...(['asset', 'claim', 'limit', 'waitMs'] as const).map(k => w.get(k).eq(v.get(k))),
  when(w.get('away').eq(v.get('away')),
    v.get('closing').match(w.get('closing').has(c => and(near(c.get('sinceMs')), mayClose(v, own.get('objectId'), c))), was => shown(v, was, w.get('closing'))),
    follows(v, w))) }, no))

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
    state.match(tx.imports.length().eq(none64), s => theImport(x => and(from(x, v.get('away'), s), x.get('row').cases({ Unused: u => and(u.get('actor').eq(v.get('claim')),
      u.get('importId').eq(objectImportId(tx.logId, tx.domain, o.get('objectId')))) }, no))))))))
  return rules([and(a.get('resourceId').eq(v.get('asset')), tx.deltas.length().eq(none64),
    tx.accounts.every(x => or(x.get('takenOut').eq(zero), and(x.get('owner').eq(a.get('owner')), x.get('resourceId').eq(a.get('resourceId')))))), 1501],
  [v.get('closing').match(yes, c => not(before(v, c))), 1510],
  [v.get('closing').match(and(noInputs, theImport(x => and(known(x, v.get('away')), exit(x)))), c => when(noInputs,
    c.get('state').has(s => theImport(x => and(from(x, v.get('away'), s), or(exit(x), claimed(x))))), returned(c.get('state')))), 1508])
}

/** Guards vaults, peers and messages; the same program on every ledger, whatever the terms. */
export const { program: vault, ref: VAULT_REF } = predicate(BridgeDatumTy, UnitTy, d => tx.target.cases({
  Input: i => d.cases({ Vault: v => moves(i, v),
    Peer: p => becomes(i, (_own, e) => e.cases({ Peer: q => theImport(x => handedOver(x, p, q)) }, no)),
    Deposit: m => rules([tx.accounts.any(a => and(a.get('object').is(m.get('vault')), zero.lt(a.get('takenOut')))), 1501]) }, reject(1501)),
  // Nobody makes a peer: genesis holds it, or anyone could make one that still believes a committee that handed over
  OutputInit: i => tx.outputs.at(i).match(reject(1501), o => d.cases({ Deposit: m => announced(o, zero.lt(m.get('amount')), deposited(m)),
    Exit: m => announced(o, zero.lt(m.get('amount')), burned(m)), Handover: m => announced(o, m.get('from').ne(m.get('to')), announcedBy),
    Peer: () => rules([and(bare(o), goesOn(o, 'Peer')), 1503]), Vault: v => opened(o, v) })),
  Withdrawal: i => tx.accounts.at(i).match(reject(1501), a => a.get('object').match(reject(1501), own => d.cases({ Vault: v => pays(v, own, a) }, reject(1501)))),
}, reject(1501)))

/** The messages of one kind of vault: which program guards them, and how they are written and read. */
export interface MessageKind {
  readonly ref: typeof VAULT_REF
  readonly datumTy: Ty
  readonly deposit: (m: { vault: Uint8Array; from: Uint8Array; to: Uint8Array; amount: bigint }) => NewOutput
  readonly exit: (m: { vault: Uint8Array; claim: Uint8Array; to: Payee; amount: bigint }) => NewOutput
  readonly readDeposit: (o: Guarding) => { readonly to: Uint8Array; readonly amount: bigint } | null
}
/** Whom an exit is paid to: an account, or, from a checked vault, whoever holds a ticket (`openTicket`). */
export type Payee = Uint8Array | { readonly ticket: Uint8Array }
/** The claim's policy: minted against a deposit into the vault, for whom it names, by a transition that does nothing else; burned only with an exit message. */
function claimPolicy(home: BridgeTerms['home'], away: Side, claim: Uint8Array, peer: Uint8Array, messages: MessageKind) {
  const guard = id(VAULT_REF[1]), vaultId = id(home.vault)
  const isMessage = (o: Term, kind: 'Deposit' | 'Exit', test: (m: Term) => Term) => and(guardedIn(o, id(messages.ref[1])), o.get('datumBytes').decode(messages.datumTy).has(d => d.cases({ [kind]: test }, no)))
  return predicate(UnitTy, UnitTy, () => tx.target.cases({ ResourceDelta: i => tx.deltas.at(i).match(reject(1501), d => {
    const amount = d.get('entry').get('amount')
    const deposit = (test: (m: Term) => Term) => theImport(x => and(tx.refs.any(r => and(r.get('objectId').eq(id(peer)), says(r, 'Peer', guard, p => known(x, p)))), objectIn(x, o => isMessage(o, 'Deposit', m => and(m.get('vault').eq(vaultId), test(m))))))
    return when(not(and(tx.logId.eq(id(away.logId)), tx.domain.eq(id(sha256(utf8(away.domainId)))), tx.deltas.length().eq(one))), reject(1502), d.get('direction').cases({
      Mint: () => rules([deposit(() => yes), 1506], [deposit(m => m.get('amount').eq(amount)), 1507],
        [and(tx.inputs.length().eq(none64), tx.accounts.every(a => a.get('takenOut').eq(zero)), deposit(m => amount.le(paidTo(m.get('to'), id(claim))))), 1508]),
      Burn: () => rules([and(tx.imports.length().eq(none64), tx.outputs.any(o => isMessage(o, 'Exit', m =>
        and(m.get('vault').eq(vaultId), m.get('claim').eq(id(claim)), m.get('amount').eq(amount))))), 1506]) }))
  }) }, reject(1501)))
}

const guarded = judgedBy(VAULT_REF)
const wirePeer = (p: Peer) => ({ base: optional(p.base), domain: p.domainIdHash, era: p.era, log: p.logId, trust: optional(p.trust) })
const peerDatum = (p: Peer) => wire(['Peer', wirePeer(p)])
const vaultDatum = (v: VaultTerms) => wire(['Vault', { asset: v.resourceId, away: wirePeer(v.away), claim: v.claim,
  closing: optional(v.closing && { sinceMs: v.closing.sinceMs, state: optional(v.closing.state) }), limit: u256ToBytes(v.limit), waitMs: v.waitMs }])
const messageDatum = ({ kind, ...m }: Message) => wire([{ deposit: 'Deposit', exit: 'Exit', handover: 'Handover' }[kind], 'amount' in m ? { ...m, amount: u256ToBytes(m.amount) } : m])
const message = (m: Message): NewOutput => ({ ownership: guarded, datum: messageDatum(m), redeemer: UNIT })

const readDatum = (o: Guarding) => readJudged(o, VAULT_REF)
const readState = (x: CborVal): ShownState => ({ root: id32(asRecord(x), 'root'), throughMs: int(asRecord(x), 'throughMs') })
const peerOf = (f: Record<string, CborVal>): Peer => ({ logId: id32(f, 'log'), domainIdHash: id32(f, 'domain'), era: int(f, 'era'),
  trust: optionOf(f.trust, x => fixedBytes(expectTag(x, 'bytes').value)), base: optionOf(f.base, readState) })
/** What an object other than a vault knows of another ledger; null for any other object. */
export function readPeer(o: Guarding): Peer | null {
  const d = readDatum(o)
  return d?.name === 'Peer' ? peerOf(d.fields) : null
}
/** The terms of a vault; null for any other object. What is in it is the balance of its account. */
export function readVault(o: Guarding): VaultTerms | null {
  const d = readDatum(o)
  if (d?.name !== 'Vault') return null
  const f = d.fields
  return { resourceId: id32(f, 'asset'), claim: id32(f, 'claim'), away: peerOf(asRecord(f.away!)), limit: amountOf(f, 'limit'), waitMs: int(f, 'waitMs'),
    closing: optionOf(f.closing, x => ({ sinceMs: int(asRecord(x), 'sinceMs'), state: optionOf(asRecord(x).state, readState) })) }
}
/** What a message says; null for any other object. */
export function readMessage(o: Guarding): Message | null {
  const d = readDatum(o)
  if (!d || d.name === 'Vault' || d.name === 'Peer') return null
  const f = d.fields
  if (d.name === 'Handover') return { kind: 'handover', era: int(f, 'era'), from: id32(f, 'from'), to: id32(f, 'to') }
  const base = { vault: id32(f, 'vault'), to: id32(f, 'to'), amount: amountOf(f, 'amount') }
  return d.name === 'Deposit' ? { kind: 'deposit', ...base, from: id32(f, 'from') } : { kind: 'exit', ...base, claim: id32(f, 'claim') }
}

export const claimAsset = (away: AwaySide): ResourceDescriptor =>
  asset({ ...away, authorityCutMs: 0n }, away.issuer, { name: away.name, ...(away.decimals === undefined ? {} : { decimals: away.decimals }) })
const peer = (side: Side, trust: Uint8Array | null, era = 0n): Peer => ({ logId: side.logId, domainIdHash: sha256(utf8(side.domainId)), trust, era, base: null })
/**
 * Open a vault at home, for claims on a ledger that need not exist yet: only its log's id has to be
 * known. Output 0 is the vault; its id goes into the `Bridge` that ledger is then bound with. A
 * deposit is only as good as that ledger's genesis, so depositors check it has the bridge's policy and
 * its peer. `era` is how many handovers led to the committee `trust`, 0 when left out.
 */
export function openVault(t: { resourceId: Uint8Array; away: AwaySide; trust: Uint8Array | null; era?: bigint; limit: bigint; waitMs: bigint }, by: Uint8Array, commandId = newCommandId()): IntentPlan {
  const terms: VaultTerms = { resourceId: t.resourceId, claim: claimAsset(t.away).resourceId, away: peer(t.away, t.trust, t.era),
    limit: t.limit, waitMs: t.waitMs, closing: null }
  return { signers: [by], commandId, outputs: [{ ownership: guarded, datum: vaultDatum(terms), redeemer: UNIT }] }
}
const termsOf = (o: Guarding): VaultTerms => {
  const terms = readVault(o)
  if (!terms) throw new TypeError('bridge: not a vault')
  return terms
}
const draw = (object: VersionedObject, terms: VaultTerms, amount: bigint) => ({ principalId: accountOf(object), resourceId: terms.resourceId, amount, redeemer: UNIT })
const forAccount = (object: VersionedObject, terms: VaultTerms) => ({ withdraw: accountOf(object), resourceId: terms.resourceId })
const next = (object: VersionedObject, terms: VaultTerms | Peer, more: Partial<IntentPlan>, signers: readonly Uint8Array[]): IntentPlan => ({ signers, ...more,
  inputs: [{ object, redeemer: UNIT }], outputs: [{ ownership: object.ownership, datum: 'era' in terms ? peerDatum(terms) : vaultDatum(terms), successorOf: object, redeemer: UNIT }] })

/** Pay what an exit message of the away ledger announces, out of the vault, to whom it names. `by` only carries it. */
export function payExit(object: VersionedObject, x: LedgerImport, by: Uint8Array): IntentPlan {
  const terms = termsOf(object), m = x.row.kind === 'object' ? readMessage(x.row.object) : null
  if (m?.kind !== 'exit') throw new TypeError('bridge: not an exit')
  return { signers: [by], refs: [object], withdrawals: [draw(object, terms, m.amount)], imports: [{ from: x, to: forAccount(object, terms) }],
    outputs: [credit(m.to, { resourceId: terms.resourceId, amount: m.amount })] }
}
/** Start closing: `by` holds a claim that `shows` proves (`proveBalance`), or made the deposit of a message and goes by what the vault has noted, which may be nothing. */
export function startClosing(object: VersionedObject, shows: LedgerImport | { deposit: ObjectRef }, by: Uint8Array, nowMs: bigint): IntentPlan {
  const terms = termsOf(object), closing = (state: ShownState | null): VaultTerms => ({ ...terms, closing: { sinceMs: nowMs, state } })
  return 'deposit' in shows ? next(object, closing(terms.away.base), { refs: [shows.deposit] }, [by])
    : next(object, closing(shownBy(shows)), { imports: [{ from: shows, to: object }] }, [by])
}
/**
 * On a ledger whose committee changes: say who follows it. `by` has `HANDOVER_ROLE` there, and `era`
 * is how many handovers there were before. Output 0 is the message to carry, by a state the committee
 * `from` signs, to every vault and peer that knows this ledger (`followHandover`).
 */
export const announceHandover = (m: { era: bigint; from: Uint8Array; to: Uint8Array }, by: Uint8Array, commandId = newCommandId()): IntentPlan =>
  ({ signers: [by], commandId, outputs: [message({ kind: 'handover', ...m })] })
/** Have a vault, or a bridge's peer, believe the committee that `x` announces. `by` only carries it. While a vault is closing this shows it a state too. */
export function followHandover(object: VersionedObject, x: LedgerImport, by: Uint8Array): IntentPlan {
  const m = x.row.kind === 'object' ? readMessage(x.row.object) : null
  if (m?.kind !== 'handover') throw new TypeError('bridge: not a handover')
  const after = (p: Peer): Peer => ({ ...p, trust: m.to, era: p.era + 1n, base: shownBy(x) }), known = readPeer(object), more = { imports: [{ from: x, to: object }] }
  if (known) return next(object, after(known), more, [by])
  const terms = termsOf(object)
  return next(object, { ...terms, away: after(terms.away), closing: terms.closing && closingAfter(terms.closing, shownBy(x)) }, more, [by])
}
const shownBy = ({ attestation: a }: LedgerImport): ShownState => ({ root: a.domainStateRoot, throughMs: a.executedThroughMs })
const closingAfter = (was: NonNullable<VaultTerms['closing']>, state: ShownState): VaultTerms['closing'] =>
  state.throughMs >= was.sinceMs && (!was.state || state.throughMs > was.state.throughMs) ? null : { ...was, state }
/** Show a later state of the away ledger while a vault is closing, by anything proven from it (`proveRow`). */
export function showState(object: VersionedObject, x: LedgerImport, by: Uint8Array): IntentPlan {
  const terms = termsOf(object), state = shownBy(x)
  if (!terms.closing) throw new TypeError('bridge: not closing')
  return next(object, { ...terms, closing: closingAfter(terms.closing, state) }, { imports: [{ from: x, to: object }] }, [by])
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

const SIGNED: MessageKind = { ref: VAULT_REF, datumTy: BridgeDatumTy, deposit: m => message({ kind: 'deposit', ...m }), readDeposit: o => { const m = readMessage(o); return m?.kind === 'deposit' ? m : null },
  exit({ to, ...m }) {
    if ('ticket' in to) throw new TypeError('bridge: this vault knows no tickets')
    return message({ kind: 'exit', to, ...m })
  } }
/** What the away ledger needs of one bridge, from its terms alone: everyone who knows them gets the same policy and the same claim. */
export class Bridge {
  /** Decides the claim's supply; the away ledger must know it, and `vault`. */
  readonly policy: { readonly program: Program; readonly ref: readonly ['cas', Uint8Array] }
  /** The claim, to define on the away ledger. */
  readonly claim: ResourceDescriptor
  /** What the away ledger knows of home, to put in its genesis. It is one object, so it changes for everyone at once, and no other can take its place. */
  readonly peer: VersionedObject
  constructor(readonly terms: BridgeTerms, readonly messages: MessageKind = SIGNED) {
    const { home, away, trust, era } = terms
    if (equalBytes(home.logId, away.logId) && home.domainId === away.domainId) throw new TypeError('bridge: one ledger')
    const base = claimAsset(away)
    const datum = peerDatum(peer(home, trust, era)), objectId = prefixedHash('chronolog-ledger/kit/bridge/peer/v1', wire([base.resourceId, home.vault, datum]))
    this.peer = { objectId, version: 0n, domainId: away.domainId, ownership: guarded, resources: [], datum, capability: null,
      provenance: { originLogId: away.logId, originDomainId: away.domainId, createdTxId: none } }
    this.policy = claimPolicy(home, away, base.resourceId, objectId, messages)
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
      outputs: [this.messages.deposit({ vault: object.objectId, ...p }), credit(accountOf(object), { resourceId, amount: p.amount })] }
  }
  /** Away: mint what a deposit announces, into the account of whom it names. `known` is the peer as it is now; `by` only carries the message. */
  receive(known: VersionedObject, x: LedgerImport, by: Uint8Array): IntentPlan {
    if (!equalBytes(known.objectId, this.peer.objectId)) throw new TypeError('bridge: another peer')
    const m = x.row.kind === 'object' ? this.messages.readDeposit(x.row.object) : null
    if (!m) throw new TypeError('bridge: not a deposit')
    const entry: ResourceEntry = { resourceId: this.claim.resourceId, amount: m.amount }
    return { signers: [by], refs: [known], imports: [{ from: x, to: { delta: 0 } }], deltas: [{ entry, direction: 'mint', capability: null, redeemer: UNIT }], outputs: [credit(m.to, entry)] }
  }
  /** Away: burn claims from an account, for `to` to be paid at home. Output 0 is the message to import there (`payExit`). */
  exit(p: { from: Uint8Array; to: Payee; amount: bigint }, commandId = newCommandId()): IntentPlan {
    const claim = this.claim.resourceId
    return { signers: [p.from], commandId, withdrawals: [{ principalId: p.from, resourceId: claim, amount: p.amount }],
      deltas: [{ entry: { resourceId: claim, amount: p.amount }, direction: 'burn', capability: null, redeemer: UNIT }],
      outputs: [this.messages.exit({ vault: this.terms.home.vault, claim, to: p.to, amount: p.amount })] }
  }
  /** The row that is missing from the away ledger's state while a deposit is not minted there. Prove it with `proveRow` for `returnDeposit`. */
  unminted(deposit: ObjectRef & Partial<VersionedObject>) {
    const { home } = this.terms
    return { kind: 'unused' as const, actor: this.claim.resourceId, importId: importId(home.logId, home.domainId, { kind: 'object', object: deposit as VersionedObject }, 0n) }
  }
}
