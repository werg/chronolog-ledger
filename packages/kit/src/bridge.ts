import {
  asRecord, described, equalBytes, expectTag, fixedBytes, freshObjectId, genesisId, importId, isUnits, sha256, u256ToBytes, utf8,
  type CborVal, type LedgerImport, type ObjectRef, type ResourceDescriptor, type ResourceEntry, type SignedStatement, type VersionedObject,
} from '@chronolog-ledger/core'
import { Bytes32Ty, option, recordTy, U256Ty, U64Ty, UnitTy, variantTy, type Program, type Ty } from '@chronolog-ledger/crl-ref'
import { accountOf, credit } from './accounts.js'
import { asset, policyOf } from './assets.js'
import { amountOf, id32, int, judgedBy, none, optional, optionOf, readJudged, UNIT, wire, type Guarding } from './codec.js'
import {
  and, count, held, id, no, noneOf, not, objectImportId, or, paysTo, predicate, recordOf, reject, rules, settlesNothing, signedBy, someOf, total, tx, u256, u64, when, yes, type Term,
} from './dsl.js'
import { handover, HANDOVER_FUEL, readHandover, StateTy } from './handover.js'
import type { Held, IntentPlan, NewOutput } from './intent.js'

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
 * of its own, which every bridge from that home can go by. It names the one committee it believes. A
 * committee that signs a false state can take what is in the vaults that trust it, and nothing else.
 *
 * What names what. The claim's id covers its policy, and the policy names the vault and the peer by
 * their ids, so neither can be put in place of another. Hence the order, on ledgers that have just begun
 * or have long been running: a peer away (`openPeer`), a vault at home (`openVault`), the claim that
 * follows from both, and last its founder tells the vault that claim, once (`beginVault`). Until then
 * nothing can be paid in, and depositors compare it with the one they work out themselves (`matches`).
 *
 * A committee is followed by another when more than two thirds of its weight sign so, for each contract
 * that knows the ledger (`signHandover`). Anyone carries that there (`followHandover`). From then on the
 * contract believes the new committee, and of the old one's word it keeps a single state, the last one
 * the handover names (`base`). So nothing else the old committee ever signed or will sign counts, even
 * with its keys leaked: exits it had proven are proven again, from that state or by the new committee,
 * and none is paid twice. Handovers are numbered, so one that was passed over cannot be used later. If
 * the new committee never signs anything, `base` is what the way out goes by.
 * - The old committee should sign no state after the one it names, and it is believed until the
 *   handover is carried over: do so at once.
 * - A committee that has lost its keys cannot hand over. Nobody else can for it, so that no one else can
 *   take the vault either; the last state it signed is what the way out goes by.
 *
 * The way out. When the away ledger goes silent, whoever has a claim there, or made a deposit, can
 * start closing the vault with the last state they know. For `waitMs` anyone may show a later one. A
 * state from after closing began shows the ledger is alive and opens the vault again; without one, the
 * state shown last is final. A handover meanwhile shows the state it names. Then the owners of claims in it are paid, so are the exits it holds, and
 * deposits it had not minted go back. Nobody needs the other ledger for that, only a copy of its last
 * signed state. What this asks for:
 * - someone who keeps that state must look at home once every `waitMs`, or an outdated one can win;
 * - claims held by contracts away, not by people, cannot be taken out this way;
 * - it is for a ledger that stopped. A committee that goes on signing can keep the vault open while it
 *   leaves someone's exit out.
 */
export interface Side { readonly logId: Uint8Array; readonly domainId: string }
/** Where claims are issued, by whom and under what name. The issuer has no power over their supply. */
export interface AwaySide extends Side {
  readonly issuer: Uint8Array
  readonly name: string
  readonly decimals?: number
}
export interface BridgeTerms {
  /** The asset, the ledger it is issued on, and the vault there. Amounts only, no units. */
  readonly home: Side & { readonly resourceId: Uint8Array; readonly vault: Uint8Array }
  readonly away: AwaySide
  /** The object by which the away ledger knows home (`openPeer`). */
  readonly peer: Uint8Array
}
/** A signed state of another ledger. */
export interface ShownState { readonly root: Uint8Array; readonly throughMs: bigint }
/** What a contract knows of another ledger. */
export interface Peer {
  readonly logId: Uint8Array
  readonly domainIdHash: Uint8Array
  /** The hash of the committee it believes. */
  readonly trust: Uint8Array
  /** How many handovers led to that committee: the number of the next one. */
  readonly era: bigint
  /** The state the last handover named; null before the first. The committee is believed about later states only. */
  readonly base: ShownState | null
}
export interface VaultTerms {
  /** The asset the vault keeps. */
  readonly resourceId: Uint8Array
  /** The claim on it that the away ledger issues: null until its founder says so (`beginVault`), and the same for good from then on. */
  readonly claim: Uint8Array | null
  readonly founder: Uint8Array
  readonly away: Peer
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
  1506: 'bridge:no_message', 1507: 'bridge:wrong_amount', 1508: 'bridge:wrong_payout', 1509: 'bridge:not_open', 1510: 'bridge:not_closed', 1511: 'bridge:bad_change', 1512: 'bridge:bad_handover' }
/** How far the time closing began may be from that of the transition that begins it. */
export const CLOSING_SLACK_MS = 600_000n

const DepositTy = recordTy({ amount: U256Ty, from: Bytes32Ty, to: Bytes32Ty, vault: Bytes32Ty })
const ExitTy = recordTy({ amount: U256Ty, claim: Bytes32Ty, to: Bytes32Ty, vault: Bytes32Ty })
const PeerTy = recordTy({ base: option(StateTy), domain: Bytes32Ty, era: U64Ty, log: Bytes32Ty, trust: Bytes32Ty })
const ClosingTy = recordTy({ sinceMs: U64Ty, state: option(StateTy) })
const VaultTy = recordTy({ asset: Bytes32Ty, away: PeerTy, claim: option(Bytes32Ty), closing: option(ClosingTy), founder: Bytes32Ty, limit: U256Ty, waitMs: U64Ty })
export const BridgeDatumTy = variantTy({ Deposit: DepositTy, Exit: ExitTy, Peer: PeerTy, Vault: VaultTy })

const zero = u256(0n), none64 = u64(0n), one = u64(1n)
/** Whether the bridge guards an object and judged its creation: only then does its datum mean anything. */
const guardedIn = (o: Term, guard: Term) => o.get('ownership').cases({ OwnedByPredicate: g => and(g.get('predicateRef').eq(guard), g.get('checkOnInit')) }, no)
const says = (o: Term, kind: 'Deposit' | 'Exit' | 'Peer' | 'Vault', guard: Term, test: (x: Term) => Term) =>
  and(guardedIn(o, guard), o.get('datumBytes').decode(BridgeDatumTy).has(d => d.cases({ [kind]: test }, no)))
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
  x.get('committee').eq(p.get('trust')), p.get('base').match(yes, s => s.get('throughMs').lt(x.get('throughMs'))))))
/** A state a vault notes is not from the future: no true one would be later than that for as long. */
const isPast = (x: Term) => x.get('throughMs').le(tx.now)
/** Whether `s` is a later state than the one noted, or none was. */
const later = (noted: Term, s: Term) => noted.match(yes, n => n.get('throughMs').lt(s.get('throughMs')))
const notEarlier = (noted: Term, s: Term) => or(noted.is(s), later(noted, s))
/** `q` is what `p` becomes by the handover `h`, whose state is no older than the one noted. */
const handedOver = (h: Term, p: Term, q: Term) => and(notEarlier(p.get('base'), h.get('last')), p.get('era').add(one).has(era => q.eq(recordOf(PeerTy,
  { base: someOf(h.get('last')), domain: p.get('domain'), era, log: p.get('log'), trust: h.get('to') }))))
const handed = (i: Term, p: Term, otherwise: Term, then: (h: Term) => Term) => tx.inputs.at(i).match(reject(1501), own =>
  handover({ contract: own.get('objectId'), trust: p.get('trust'), era: p.get('era') }, otherwise, then))

/** A message is true when it is made: as much was paid into an open vault, or as much of the claim was burned. */
const deposited = (m: Term) => rules([tx.refs.any(r => and(r.get('objectId').eq(m.get('vault')), says(r, 'Vault', tx.self, v => and(v.get('closing').isNone(), not(v.get('claim').isNone()))))), 1509],
  [and(settlesNothing, tx.refs.any(r => and(r.get('objectId').eq(m.get('vault')), says(r, 'Vault', tx.self, v => tx.accounts.any(a => and(a.get('object').is(m.get('vault')),
    a.get('resourceId').eq(v.get('asset')), a.get('takenOut').eq(zero), a.get('paidIn').eq(m.get('amount')),
    a.get('balance').has(b => b.add(m.get('amount')).has(n => n.le(v.get('limit')))))))))), 1505])
const burned = (m: Term) => rules([and(change('Mint', m.get('claim')).is(zero), change('Burn', m.get('claim')).is(m.get('amount'))), 1505])
const announced = (o: Term, sound: Term, truth: Term) => when(
  not(and(bare(o), sound, isFresh(o))), reject(1503),
  when(count(tx.outputs, x => guardedIn(x, tx.self)).eq(one), truth, reject(1504)))
/** A vault is opened open and without its claim, and neither it nor a peer with a state of the other ledger noted. What they become later is for the one there was to judge. */
const opened = (o: Term, v: Term) => rules([and(bare(o), zero.lt(v.get('limit')), or(
  and(isFresh(o), v.get('closing').isNone(), v.get('claim').isNone(), v.get('away').get('base').isNone()), goesOn(o, 'Vault'))), 1503])
/** Anyone may make a peer that believes whom they like. A policy goes by one alone, named by its id, so another says nothing to it, such as one that still believes a committee that handed over. */
const met = (o: Term, p: Term) => rules([and(bare(o), or(and(isFresh(o), p.get('base').isNone()), goesOn(o, 'Peer'))), 1503])
const isFresh = (o: Term) => o.get('identity').cases({ Fresh: () => yes }, no)
const goesOn = (o: Term, kind: 'Peer' | 'Vault') => o.get('identity').cases({ Successor: i => tx.inputs.at(i).has(p => says(p, kind, tx.self, () => yes)) }, no)

const before = (v: Term, c: Term) => c.get('sinceMs').add(v.get('waitMs')).match(yes, end => tx.now.lt(end))
/** Someone with a claim in the state they show, or someone who made a deposit and shows no more than the vault has noted. */
const mayClose = (v: Term, vault: Term, c: Term) => or(
  and(tx.imports.length().eq(none64), c.get('state').eq(v.get('away').get('base')),
    tx.refs.any(r => says(r, 'Deposit', tx.self, m => and(m.get('vault').eq(vault), signedBy(m.get('from')))))),
  theImport(x => and(known(x, v.get('away')), isPast(x), c.get('state').is(stateOf(x)),
    x.get('row').cases({ Account: a => and(v.get('claim').is(a.get('resourceId')), signedBy(a.get('owner'))) }, no))))
const near = (at: Term) => and(at.add(u64(CLOSING_SLACK_MS)).has(t => tx.now.le(t)), tx.now.add(u64(CLOSING_SLACK_MS)).has(t => at.le(t)))
/** A later state from before closing began takes the place of the last one shown; one from after that opens the vault. */
const afterShowing = (was: Term, s: Term) => when(and(later(was.get('state'), s), was.get('sinceMs').le(s.get('throughMs'))), noneOf(ClosingTy),
  someOf(recordOf(ClosingTy, { sinceMs: was.get('sinceMs'), state: someOf(s) })))
const shown = (v: Term, was: Term, becomes: Term) =>
  and(before(v, was), theImport(x => and(known(x, v.get('away')), isPast(x), later(was.get('state'), stateOf(x)), becomes.eq(afterShowing(was, stateOf(x))))))
/** A handover, open or closing: then no older a state than the one shown last, and while there is time. */
const follows = (h: Term, v: Term, w: Term) => and(handedOver(h, v.get('away'), w.get('away')), v.get('closing').match(w.get('closing').isNone(),
  was => and(before(v, was), notEarlier(was.get('state'), h.get('last')), w.get('closing').eq(afterShowing(was, h.get('last'))))))
/** What an object becomes: the same under the same guard, but for what `test` allows. */
const becomes = (i: Term, test: (own: Term, d: Term) => Term) => rules([tx.inputs.at(i).has(own => tx.outputs.any(o => and(
  o.get('identity').cases({ Successor: j => j.eq(i) }, no), o.get('ownership').eq(own.get('ownership')), o.get('datumBytes').decode(BridgeDatumTy).has(d => test(own, d))))), 1511])
const same = (v: Term, w: Term, ...fields: string[]) => and(...fields.map(k => w.get(k).eq(v.get(k))))
const sameTerms = (v: Term, w: Term) => same(v, w, 'asset', 'claim', 'founder', 'limit', 'waitMs')
const begins = (v: Term, w: Term) => and(v.get('claim').isNone(), not(w.get('claim').isNone()), signedBy(v.get('founder')), same(v, w, 'asset', 'away', 'closing', 'founder', 'limit', 'waitMs'))
const moves = (i: Term, v: Term) => handed(i, v.get('away'), becomes(i, (own, d) => d.cases({ Vault: w => or(begins(v, w), and(sameTerms(v, w), w.get('away').eq(v.get('away')),
  v.get('closing').match(w.get('closing').has(c => and(near(c.get('sinceMs')), mayClose(v, own.get('objectId'), c))), was => shown(v, was, w.get('closing'))))) }, no)),
h => becomes(i, (_own, d) => d.cases({ Vault: w => and(sameTerms(v, w), follows(h, v, w)) }, no)))

/** What a transition that takes money out of the vault must look like, whoever it pays: it does nothing else. */
const pays = (v: Term, vault: Term, a: Term) => {
  const inputs = tx.inputs.length(), amount = a.get('takenOut'), noInputs = inputs.eq(none64)
  const exact = (m: Term) => and(m.get('amount').eq(amount), paidTo(m.get('to'), v.get('asset')).has(n => amount.le(n)))
  const exit = (x: Term) => objectIn(x, o => says(o, 'Exit', tx.self, m => and(m.get('vault').eq(vault), v.get('claim').is(m.get('claim')), exact(m))))
  const claimed = (x: Term) => x.get('row').cases({
    Account: r => and(v.get('claim').is(r.get('resourceId')), r.get('balance').eq(amount), signedBy(r.get('owner'))),
    Object: o => o.get('ownership').cases({ OwnedByPrincipal: who => and(signedBy(who), v.get('claim').has(c => held(o, c).eq(amount))) }, no) }, no)
  /** The message of a deposit is used up to pay it back, and the final state shows no claim was minted for it. */
  const returned = (state: Term) => and(inputs.eq(one), tx.inputs.at(none64).has(o => says(o, 'Deposit', tx.self, m => and(m.get('vault').eq(vault), m.get('amount').eq(amount),
    paidTo(m.get('from'), v.get('asset')).has(n => amount.le(n)),
    state.match(tx.imports.length().eq(none64), s => theImport(x => and(from(x, v.get('away'), s), x.get('row').cases({ Unused: u => and(v.get('claim').is(u.get('actor')),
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
    Peer: p => handed(i, p, reject(1511), h => becomes(i, (_own, e) => e.cases({ Peer: q => handedOver(h, p, q) }, no))),
    Deposit: m => rules([tx.accounts.any(a => and(a.get('object').is(m.get('vault')), zero.lt(a.get('takenOut')))), 1501]) }, reject(1501)),
  OutputInit: i => tx.outputs.at(i).match(reject(1501), o => d.cases({ Deposit: m => announced(o, zero.lt(m.get('amount')), deposited(m)),
    Exit: m => announced(o, zero.lt(m.get('amount')), burned(m)),
    Peer: p => met(o, p), Vault: v => opened(o, v) })),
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
/** The claim's policy: minted against a deposit into the vault, for whom it names, by a transition that does nothing else; burned only with an exit message for that vault. */
function claimPolicy({ home, away, peer }: BridgeTerms, messages: MessageKind) {
  const guard = id(VAULT_REF[1]), forVault = (m: Term) => m.get('vault').eq(id(home.vault))
  const isMessage = (o: Term, kind: 'Deposit' | 'Exit', test: (m: Term) => Term) => and(guardedIn(o, id(messages.ref[1])), o.get('datumBytes').decode(messages.datumTy).has(d => d.cases({ [kind]: test }, no)))
  const met = (test: (p: Term) => Term) => tx.refs.any(r => and(r.get('objectId').eq(id(peer)), says(r, 'Peer', guard, test)))
  return predicate(UnitTy, UnitTy, () => tx.target.cases({ ResourceDelta: i => tx.deltas.at(i).match(reject(1501), d => {
    const amount = d.get('entry').get('amount'), claim = d.get('entry').get('resourceId')
    const deposit = (test: (m: Term) => Term) => theImport(x => met(p => and(known(x, p), objectIn(x, o => isMessage(o, 'Deposit', m => and(forVault(m), test(m)))))))
    return when(not(and(tx.logId.eq(id(away.logId)), tx.domain.eq(id(sha256(utf8(away.domainId)))), tx.deltas.length().eq(one))), reject(1502), d.get('direction').cases({
      Mint: () => rules([deposit(() => yes), 1506], [deposit(m => m.get('amount').eq(amount)), 1507],
        [and(tx.inputs.length().eq(none64), tx.accounts.every(a => a.get('takenOut').eq(zero)), deposit(m => paidTo(m.get('to'), claim).has(n => amount.le(n)))), 1508]),
      Burn: () => rules([and(tx.imports.length().eq(none64), tx.outputs.any(o => isMessage(o, 'Exit', m =>
        and(forVault(m), m.get('claim').eq(claim), m.get('amount').eq(amount))))), 1506]) }))
  }) }, reject(1501)))
}

const guarded = judgedBy(VAULT_REF)
const wirePeer = (p: Peer) => ({ base: optional(p.base), domain: p.domainIdHash, era: p.era, log: p.logId, trust: p.trust })
const peerDatum = (p: Peer) => wire(['Peer', wirePeer(p)])
const vaultDatum = (v: VaultTerms) => wire(['Vault', { asset: v.resourceId, away: wirePeer(v.away), claim: optional(v.claim), founder: v.founder,
  closing: optional(v.closing && { sinceMs: v.closing.sinceMs, state: optional(v.closing.state) }), limit: u256ToBytes(v.limit), waitMs: v.waitMs }])
const messageDatum = ({ kind, ...m }: Message) => wire([{ deposit: 'Deposit', exit: 'Exit' }[kind], { ...m, amount: u256ToBytes(m.amount) }])
const message = (m: Message): NewOutput => ({ ownership: guarded, datum: messageDatum(m), redeemer: UNIT })

const readDatum = (o: Guarding) => readJudged(o, VAULT_REF)
const readState = (x: CborVal): ShownState => ({ root: id32(asRecord(x), 'root'), throughMs: int(asRecord(x), 'throughMs') })
const peerOf = (f: Record<string, CborVal>): Peer => ({ logId: id32(f, 'log'), domainIdHash: id32(f, 'domain'), era: int(f, 'era'),
  trust: id32(f, 'trust'), base: optionOf(f.base, readState) })
/** What the away ledger knows of home; null for any other object. */
export function readPeer(o: Guarding): Peer | null {
  const d = readDatum(o)
  return d?.name === 'Peer' ? peerOf(d.fields) : null
}
/** The terms of a vault; null for any other object. What is in it is the balance of its account. */
export function readVault(o: Guarding): VaultTerms | null {
  const d = readDatum(o)
  if (d?.name !== 'Vault') return null
  const f = d.fields
  return { resourceId: id32(f, 'asset'), claim: optionOf(f.claim, x => expectTag(x, 'bytes').value), founder: id32(f, 'founder'), away: peerOf(asRecord(f.away!)), limit: amountOf(f, 'limit'), waitMs: int(f, 'waitMs'),
    closing: optionOf(f.closing, x => ({ sinceMs: int(asRecord(x), 'sinceMs'), state: optionOf(asRecord(x).state, readState) })) }
}
/** What a message says; null for any other object. */
export function readMessage(o: Guarding): Message | null {
  const d = readDatum(o)
  if (!d || d.name === 'Vault' || d.name === 'Peer') return null
  const f = d.fields
  const base = { vault: id32(f, 'vault'), to: id32(f, 'to'), amount: amountOf(f, 'amount') }
  return d.name === 'Deposit' ? { kind: 'deposit', ...base, from: id32(f, 'from') } : { kind: 'exit', ...base, claim: id32(f, 'claim') }
}

/** The claim of a bridge, with the policy that decides its supply: everyone who knows the terms gets the same. */
function claimOf(terms: BridgeTerms, messages: MessageKind) {
  const { away } = terms, policy = claimPolicy(terms, messages), { resourceId: _, ...plain } = asset({ ...away, authorityCutMs: 0n }, away.issuer, { name: away.name, ...(away.decimals === undefined ? {} : { decimals: away.decimals }) })
  return { policy, claim: described({ ...plain, supplyPolicy: 'predicate-controlled', policyPredicateRef: policy.ref }) }
}
const peerOn = (side: Side, trust: Uint8Array, era = 0n): Peer => ({ logId: side.logId, domainIdHash: sha256(utf8(side.domainId)), trust, era, base: null })
/** What an away ledger is told of a home: the committee `trust` it believes, and how many handovers led to that, 0 when left out. */
export interface Meets { readonly home: Side; readonly trust: Uint8Array; readonly era?: bigint }
/** Away: an object by which the ledger knows a home from now on. Output 0 is it; its id goes into the terms of every bridge from there. */
export const openPeer = ({ home, trust, era }: Meets, by: Uint8Array): IntentPlan => ({ signers: [by], outputs: [{ ownership: guarded, datum: peerDatum(peerOn(home, trust, era)), redeemer: UNIT }] })
/** The same as object number `at` of a ledger's genesis, whose id is known before anything else is. */
export function peerObject(away: Side, at: number, { home, trust, era }: Meets): VersionedObject {
  const createdTxId = genesisId(away.logId, away.domainId)
  return { objectId: freshObjectId(createdTxId, at), version: 0n, domainId: away.domainId, ownership: guarded, resources: [], datum: peerDatum(peerOn(home, trust, era)), capability: null,
    provenance: { originLogId: away.logId, originDomainId: away.domainId, createdTxId } }
}
/**
 * Open a vault at home, for claims on a ledger that need not exist yet: only its log's id has to be
 * known. Output 0 is the vault; its id goes into the terms of the `Bridge`. `era` is how many handovers
 * led to the committee `trust`, 0 when left out. Its founder, `by`, then tells it the claim (`beginVault`).
 */
export function openVault(t: { resourceId: Uint8Array; away: Side; trust: Uint8Array; era?: bigint; limit: bigint; waitMs: bigint }, by: Uint8Array): IntentPlan {
  const terms: VaultTerms = { resourceId: t.resourceId, claim: null, founder: by, away: peerOn(t.away, t.trust, t.era),
    limit: t.limit, waitMs: t.waitMs, closing: null }
  return { signers: [by], outputs: [{ ownership: guarded, datum: vaultDatum(terms), redeemer: UNIT }] }
}
const termsOf = (o: Guarding): VaultTerms => {
  const terms = readVault(o)
  if (!terms) throw new TypeError('bridge: not a vault')
  return terms
}
const draw = (object: VersionedObject, terms: VaultTerms, amount: bigint) => ({ principalId: accountOf(object), resourceId: terms.resourceId, amount, redeemer: UNIT })
const forAccount = (object: VersionedObject, terms: VaultTerms) => ({ withdraw: accountOf(object), resourceId: terms.resourceId })
const next = (object: VersionedObject, terms: VaultTerms | Peer, more: Partial<IntentPlan>, signers: readonly Uint8Array[], fuel?: bigint): IntentPlan => ({ signers, ...more,
  inputs: [{ object, redeemer: UNIT, ...(fuel && { fuel }) }], outputs: [{ ownership: object.ownership, datum: 'era' in terms ? peerDatum(terms) : vaultDatum(terms), successorOf: object, redeemer: UNIT }] })

/** Once, by the founder: the claim (`Bridge.claim`) the vault answers for. A deposit is only as good as the ledger that has it, so depositors look at that, at its peer, and at `matches`. */
export function beginVault(object: VersionedObject, claim: Uint8Array): IntentPlan {
  const terms = termsOf(object)
  return next(object, { ...terms, claim }, {}, [terms.founder])
}
/** Pay what an exit message of the away ledger announces, out of the vault, to whom it names. `by` only carries it. */
export function payExit(object: VersionedObject, x: LedgerImport, by: Uint8Array): IntentPlan {
  const terms = termsOf(object), m = x.row.kind === 'object' ? readMessage(x.row.object) : null
  if (m?.kind !== 'exit') throw new TypeError('bridge: not an exit')
  return { signers: [by], refs: [object], withdrawals: [draw(object, terms, m.amount)], imports: [{ from: x, to: forAccount(object, terms) }],
    outputs: [credit(m.to, { resourceId: terms.resourceId, amount: m.amount })] }
}
/** Start closing: `by` holds a claim that `shows` proves (`proveBalance`), or made the deposit of a message and goes by what the vault has noted, which may be nothing. */
export function startClosing(object: VersionedObject, shows: LedgerImport | { deposit: Held }, by: Uint8Array, nowMs: bigint): IntentPlan {
  const terms = termsOf(object), closing = (state: ShownState | null): VaultTerms => ({ ...terms, closing: { sinceMs: nowMs, state } })
  return 'deposit' in shows ? next(object, closing(terms.away.base), { refs: [shows.deposit] }, [by])
    : next(object, closing(shownBy(shows)), { imports: [{ from: shows, to: object }] }, [by])
}
/** Have a vault, or a bridge's peer, believe the committee that the one it believes hands over to (`signHandover`). `by` only carries it. While a vault is closing this shows it a state too. */
export function followHandover(object: VersionedObject, statements: readonly SignedStatement[], by: Uint8Array): IntentPlan {
  const { to, last } = readHandover(statements), after = <P extends Peer>(p: P): P => ({ ...p, trust: to, era: p.era + 1n, base: last }), known = readPeer(object)
  if (known) return next(object, after(known), { statements }, [by], HANDOVER_FUEL)
  const terms = termsOf(object)
  return next(object, { ...terms, away: after(terms.away), closing: terms.closing && closingAfter(terms.closing, last) }, { statements }, [by], HANDOVER_FUEL)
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
const claims = (resources: readonly ResourceEntry[], claim: Uint8Array | null) => resources.reduce((n, r) => n + (claim && equalBytes(r.resourceId, claim) && !isUnits(r) ? r.amount : 0n), 0n)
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
  constructor(readonly terms: BridgeTerms, readonly messages: MessageKind = SIGNED) {
    const { home, away } = terms
    if (equalBytes(home.logId, away.logId) && home.domainId === away.domainId) throw new TypeError('bridge: one ledger')
    const { policy, claim } = claimOf(terms, messages)
    this.policy = policy
    this.claim = claim
  }
  /** Whether a vault is this bridge's: its object, what it keeps, and whose claims it answers for. */
  matches(object: VersionedObject): boolean {
    const v = readVault(object), { home, away } = this.terms
    return v !== null && equalBytes(object.objectId, home.vault) && equalBytes(v.resourceId, home.resourceId) && v.claim !== null && equalBytes(v.claim, this.claim.resourceId) &&
      equalBytes(v.away.logId, away.logId) && equalBytes(v.away.domainIdHash, sha256(utf8(away.domainId)))
  }
  /** Whether an object of the away ledger is what this bridge knows home by, and tells of the home it should. Whom it believes about that home is for whoever asks to judge (`readPeer`). */
  meets(object: VersionedObject): boolean {
    const p = readPeer(object), { home, peer } = this.terms
    return p !== null && equalBytes(object.objectId, peer) && equalBytes(p.logId, home.logId) && equalBytes(p.domainIdHash, sha256(utf8(home.domainId)))
  }
  /** At home: pay from an account into the vault, for `to` on the other ledger. Output 0 is the message to import there. */
  deposit(object: VersionedObject, p: { from: Uint8Array; to: Uint8Array; amount: bigint }): IntentPlan {
    if (!this.matches(object)) throw new TypeError('bridge: another vault')
    const { resourceId } = this.terms.home
    return { signers: [p.from], refs: [object], withdrawals: [{ principalId: p.from, resourceId, amount: p.amount }],
      outputs: [this.messages.deposit({ vault: object.objectId, ...p }), credit(accountOf(object), { resourceId, amount: p.amount })] }
  }
  /** Away: mint what a deposit announces, into the account of whom it names. `known` is the peer as it is now; `by` only carries the message. */
  receive(known: VersionedObject, x: LedgerImport, by: Uint8Array): IntentPlan {
    if (!this.meets(known)) throw new TypeError('bridge: another peer')
    const m = x.row.kind === 'object' ? this.messages.readDeposit(x.row.object) : null
    if (!m) throw new TypeError('bridge: not a deposit')
    const entry: ResourceEntry = { resourceId: this.claim.resourceId, amount: m.amount }
    return { signers: [by], refs: [known], guards: policyOf(this.claim), imports: [{ from: x, to: { delta: 0 } }], deltas: [{ entry, direction: 'mint', capability: null, redeemer: UNIT }], outputs: [credit(m.to, entry)] }
  }
  /** Away: burn claims from an account, for `to` to be paid at home. Output 0 is the message to import there (`payExit`). */
  exit(p: { from: Uint8Array; to: Payee; amount: bigint }): IntentPlan {
    const claim = this.claim.resourceId
    return { signers: [p.from], guards: policyOf(this.claim), withdrawals: [{ principalId: p.from, resourceId: claim, amount: p.amount }],
      deltas: [{ entry: { resourceId: claim, amount: p.amount }, direction: 'burn', capability: null, redeemer: UNIT }],
      outputs: [this.messages.exit({ vault: this.terms.home.vault, claim, to: p.to, amount: p.amount })] }
  }
  /** The row that is missing from the away ledger's state while a deposit is not minted there. Prove it with `proveRow` for `returnDeposit`. */
  unminted(deposit: ObjectRef & Partial<VersionedObject>) {
    const { home } = this.terms
    return { kind: 'unused' as const, actor: this.claim.resourceId, importId: importId(home.logId, home.domainId, { kind: 'object', object: deposit as VersionedObject }, 0n) }
  }
}
