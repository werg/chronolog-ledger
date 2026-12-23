import { asRecord, equalBytes, expectTag, isUnits, rulesHash, sha256, u256ToBytes, utf8, type LedgerImport, type LedgerRules, type SignedStatement, type VersionedObject } from '@chronolog-ledger/core'
import { UnitTy, type Ty } from '@chronolog-ledger/crl-ref'
import { accountOf, credit } from './accounts.js'
import { Bridge, type BridgeTerms, type MessageKind, type Side } from './bridge.js'
import { amountOf, id32, int, judgedBy, none, optional, optionOf, readJudged, UNIT, wire, type Guarding } from './codec.js'
import type { Held, IntentPlan } from './intent.js'
import { and, count, held, id, no, not, objectImportId, or, paysTo, predicate, recordOf, reject, rules, settlesNothing, signedBy, total, tx, u256, u64, when, yes, type Term } from './dsl.js'
import { handover, HANDOVER_FUEL, readHandover } from './handover.js'
import { bare, guardedIn, isFresh, near, NOTES_REF, NotesDatumTy, passed, ticketTo } from './notes.js'
import {
  CheckedDatumTy, postBond, POSTS_REF, PostsDatumTy, readAway, readCheckedTerms, readPost, TipTy, wireAway, wireTerms, type CheckedAway, type CheckedTerms,
} from './posts.js'

/** The least a vault may give people to ask, and to answer: with none, it would be a signed vault that calls itself checked. */
export const LEAST_MS = 3_600_000n
const zero = u256(0n), none64 = u64(0n), one = u64(1n)
const says = (o: Term, kind: 'Deposit' | 'Exit' | 'Vault', test: (x: Term) => Term) => and(guardedIn(o, tx.self), o.get('datumBytes').decode(CheckedDatumTy).has(d => d.cases({ [kind]: test }, no)))
const isPost = (o: Term, test: (p: Term) => Term) => and(guardedIn(o, id(POSTS_REF[1])), o.get('datumBytes').decode(PostsDatumTy).has(d => d.cases({ Post: test }, no)))
const isTicket = (o: Term, test: (k: Term) => Term) => and(guardedIn(o, id(NOTES_REF[1])), o.get('datumBytes').decode(NotesDatumTy).has(d => d.cases({ Ticket: test }, no)))
const paidTo = (to: Term, resource: Term) => total(tx.outputs, o => when(paysTo(o, to), held(o, resource), zero))
const change = (direction: 'Mint' | 'Burn', resource: Term) => total(tx.deltas, d => when(
  and(d.get('entry').get('resourceId').eq(resource), d.get('direction').cases({ [direction]: () => yes }, no)), d.get('entry').get('amount'), zero))
/** The transition's one import, for this very predicate to act on, shown from the last state that stood. Its root says all that is in it, so who signed the proof is no matter. */
const inTip = (v: Term, test: (row: Term) => Term) => and(tx.imports.length().eq(one), tx.imports.at(none64).has(x => and(x.get('target').eq(tx.target),
  x.get('sourceLogId').eq(v.get('away').get('log')), x.get('sourceDomainIdHash').eq(v.get('away').get('domain')),
  v.get('tip').has(s => and(s.get('root').eq(x.get('stateRoot')), s.get('throughMs').eq(x.get('throughMs')))), test(x.get('row')))))

/** A message is true when it is made, alone and with nothing in it: as much was paid into an open vault, or as much of the claim was burned. */
const message = (o: Term, m: Term, truth: Term) => rules([and(bare(o), isFresh(o), zero.lt(m.get('amount')),
  count(tx.outputs, x => guardedIn(x, tx.self)).eq(one)), 1503], [truth, 1505])
const deposited = (m: Term) => and(settlesNothing, tx.refs.any(r => and(r.get('objectId').eq(m.get('vault')), says(r, 'Vault', v => and(v.get('closing').isNone(), not(v.get('tip').isNone()),
  tx.accounts.any(a => and(a.get('object').is(m.get('vault')), a.get('resourceId').eq(v.get('terms').get('asset')), a.get('takenOut').eq(zero), a.get('paidIn').eq(m.get('amount')),
    a.get('balance').has(b => b.add(m.get('amount')).has(n => n.le(v.get('limit')))))))))))
const burned = (m: Term) => and(change('Mint', m.get('claim')).is(zero), change('Burn', m.get('claim')).is(m.get('amount')))
const sum = (a: Term, b: Term, limit: Term) => a.add(b).has(n => n.le(limit))
/** Every question can still be answered, and struck, before its post stands; and a post made when closing starts can stand before it ends. */
const opened = (o: Term, v: Term) => { const t = v.get('terms'), least = u64(LEAST_MS)
  return rules([and(bare(o), or(o.get('identity').cases({ Successor: i => tx.inputs.at(i).has(b => says(b, 'Vault', () => yes)) }, no),
    and(isFresh(o), zero.lt(v.get('limit')), v.get('closing').isNone(), v.get('claim').isNone(), v.get('tip').isNone(), least.le(t.get('askMs')), least.le(t.get('answerMs')),
      t.get('answerMs').add(t.get('answerMs')).has(n => sum(n, t.get('askMs'), t.get('finalMs'))), sum(t.get('finalMs'), t.get('finalMs'), t.get('closeMs'))))), 1503]) }

type Changes = Readonly<Record<string, (x: Term) => Term>>
/** `w` is `v` but for the fields named, whose new values pass their tests. */
const changes = (v: Term, w: Term, changed: Changes) => and(...(v.ty as Extract<Ty, { tag: 'record' }>).fields.map(([k]) => changed[k]?.(w.get(k)) ?? w.get(k).eq(v.get(k))))
const closed = (v: Term) => v.get('closing').has(c => passed(c, v.get('terms').get('closeMs')))
const moves = (own: Term, v: Term, w: Term) => {
  const is = (changed: Changes) => changes(v, w, changed)
  /**
   * A post whose time is up, from the last state that stood, about the ledger as the vault knows it. The
   * vault looks at the time itself: a post is also used up when it is struck or its steps are shown, and
   * its guard then judges that, not this.
   */
  const stands = tx.inputs.any(p => isPost(p, q => { const c = q.get('claim')
    return and(q.get('vault').eq(own), q.get('terms').eq(v.get('terms')), passed(q.get('atMs'), v.get('terms').get('finalMs')), q.get('away').eq(v.get('away')), v.get('tip').has(s => s.get('post').eq(q.get('base'))),
      is({ tip: x => x.is(recordOf(TipTy, { clockMs: c.get('toMs'), post: p.get('objectId'), root: c.get('to'), throughMs: c.get('throughMs') })),
        // A state from after closing began shows that the ledger is alive
        closing: x => v.get('closing').match(x.isNone(), since => when(since.le(c.get('throughMs')), x.isNone(), x.is(since))) })) }))
  const begins = and(v.get('tip').isNone(), signedBy(v.get('founder')), is({ claim: x => not(x.isNone()), tip: x => x.has(s => and(s.get('post').eq(id(new Uint8Array(32))), near(s.get('throughMs')), near(s.get('clockMs')))) }))
  /** The last state that stood has grown old, and someone with a claim in it, or who made a deposit, wants out. */
  const closes = and(v.get('closing').isNone(), v.get('tip').has(s => passed(s.get('throughMs'), v.get('terms').get('closeMs'))), is({ closing: x => x.has(near) }),
    or(and(tx.imports.length().eq(none64), tx.refs.any(r => says(r, 'Deposit', m => and(m.get('vault').eq(own), signedBy(m.get('from')))))),
      inTip(v, row => row.cases({ Account: a => and(v.get('claim').is(a.get('resourceId')), signedBy(a.get('owner'))) }, no))))
  return and(not(closed(v)), or(begins, stands, closes))
}
/** From now on the vault goes by posts the next committee signed. What it has settled stays, and so does closing. */
const follows = (h: Term, v: Term, w: Term) => and(not(closed(v)), changes(v, w, { away: x => changes(v.get('away'), x, { era: n => h.get('era').add(one).is(n), trust: n => n.eq(h.get('to')) }) }))

/** What a transition that takes money out of the vault must look like, whoever it pays: it does nothing else. */
const pays = (v: Term, vault: Term, a: Term) => {
  const inputs = tx.inputs.length(), amount = a.get('takenOut'), noInputs = inputs.eq(none64), asset = v.get('terms').get('asset')
  const gets = (who: Term) => paidTo(who, asset).has(n => amount.le(n))
  const exit = (row: Term) => row.cases({ Object: o => says(o, 'Exit', m => and(m.get('vault').eq(vault), v.get('claim').is(m.get('claim')), m.get('amount').eq(amount), m.get('to').cases({
    Account: who => and(noInputs, gets(who)),
    Ticket: t => and(inputs.eq(one), tx.inputs.at(none64).has(i => and(i.get('objectId').eq(t), isTicket(i, k => and(k.get('vault').eq(vault), gets(k.get('holder'))))))) }))) }, no)
  const claimed = (row: Term) => and(noInputs, row.cases({ Account: r => and(v.get('claim').is(r.get('resourceId')), r.get('balance').eq(amount), signedBy(r.get('owner'))),
    Object: o => o.get('ownership').cases({ OwnedByPrincipal: who => and(signedBy(who), v.get('claim').has(c => held(o, c).eq(amount))) }, no) }, no))
  /** The message of a deposit is used up to pay it back, and the final state shows no claim was minted for it. */
  const returned = and(inputs.eq(one), tx.inputs.at(none64).has(o => says(o, 'Deposit', m => and(m.get('vault').eq(vault), m.get('amount').eq(amount), gets(m.get('from')),
    inTip(v, row => row.cases({ Unused: u => and(v.get('claim').is(u.get('actor')), u.get('importId').eq(objectImportId(tx.logId, tx.domain, o.get('objectId')))) }, no))))))
  return rules([and(a.get('resourceId').eq(asset), tx.deltas.length().eq(none64),
    tx.accounts.every(x => or(x.get('takenOut').eq(zero), and(x.get('owner').eq(a.get('owner')), x.get('resourceId').eq(a.get('resourceId')))))), 1501],
  [or(v.get('closing').isNone(), closed(v)), 1510],
  [or(inTip(v, exit), and(closed(v), or(inTip(v, claimed), returned))), 1508])
}

/**
 * Guards a vault at home that takes nobody's word for what happened away: it goes by a state only once
 * a post of it stood (`posts.ts`). Also the messages of its deposits, at home, and of exits, away.
 */
export const { program: checkedVault, ref: CHECKED_VAULT_REF } = predicate(CheckedDatumTy, UnitTy, d => tx.target.cases({
  Input: i => tx.inputs.at(i).match(reject(1501), own => d.cases({
    Vault: v => { const becomes = (test: (w: Term) => Term) => rules([tx.outputs.any(o => and(o.get('identity').cases({ Successor: j => j.eq(i) }, no), o.get('ownership').eq(own.get('ownership')),
      o.get('datumBytes').decode(CheckedDatumTy).has(e => e.cases({ Vault: test }, no)))), 1511])
      return handover({ contract: own.get('objectId'), trust: v.get('away').get('trust'), era: v.get('away').get('era') }, becomes(w => moves(own.get('objectId'), v, w)), h => becomes(w => follows(h, v, w))) },
    Deposit: m => rules([tx.accounts.any(a => and(a.get('object').is(m.get('vault')), zero.lt(a.get('takenOut')))), 1501]) }, reject(1501))),
  OutputInit: i => tx.outputs.at(i).match(reject(1501), o => d.cases({ Deposit: m => message(o, m, deposited(m)), Exit: m => message(o, m, burned(m)), Vault: v => opened(o, v) })),
  Withdrawal: i => tx.accounts.at(i).match(reject(1501), a => a.get('object').match(reject(1501), own => d.cases({ Vault: v => pays(v, own, a) }, reject(1501)))),
}, reject(1501)))

/** The last state of the other ledger that stood, and by which post. */
export interface Tip { /** The latest time any step had by then. */ readonly clockMs: bigint; readonly root: Uint8Array; readonly throughMs: bigint; readonly post: Uint8Array }
export interface CheckedVaultTerms {
  readonly terms: CheckedTerms
  /** The claim on it that the away ledger issues; null until `begin`. */
  readonly claim: Uint8Array | null
  readonly limit: bigint
  /** Who says once which claim it answers for and from which state the other ledger starts (`begin`). */
  readonly founder: Uint8Array
  readonly away: CheckedAway
  /** Null until `begin`; until then nothing can be deposited. */
  readonly tip: Tip | null
  /** When closing began; null while open. */
  readonly closing: bigint | null
}
const DAY = 86_400_000n
/** Times that leave people days to look and to answer. */
export const CHECKED_TIMES = { askMs: 3n * DAY, answerMs: DAY, finalMs: 5n * DAY, closeMs: 10n * DAY, includeMs: DAY }
const guarded = judgedBy(CHECKED_VAULT_REF)
const datumOf = (v: CheckedVaultTerms) => wire(['Vault', { ...v, away: wireAway(v.away), claim: optional(v.claim), closing: optional(v.closing), limit: u256ToBytes(v.limit), terms: wireTerms(v.terms), tip: optional(v.tip) }])
/** The terms of a vault that checks the other ledger; null for any other object, one that trusts its committee (`readVault`) included. */
export function readCheckedVault(o: Guarding): CheckedVaultTerms | null {
  const d = readJudged(o, CHECKED_VAULT_REF), f = d?.fields
  if (!f || d.name !== 'Vault') return null
  return { terms: readCheckedTerms(f.terms!), claim: optionOf(f.claim, x => expectTag(x, 'bytes').value), limit: amountOf(f, 'limit'), founder: id32(f, 'founder'), away: readAway(f.away!), closing: optionOf(f.closing, x => expectTag(x, 'uint').value),
    tip: optionOf(f.tip, x => ({ root: id32(asRecord(x), 'root'), throughMs: int(asRecord(x), 'throughMs'), post: id32(asRecord(x), 'post'), clockMs: int(asRecord(x), 'clockMs') })) }
}
const vaultOf = (o: Guarding): CheckedVaultTerms => {
  const v = readCheckedVault(o)
  if (!v) throw new TypeError('checked: not a checked vault')
  return v
}
/** What `post` needs of a vault. */
export const postable = (object: VersionedObject) => ({ object, ...vaultOf(object) })
const readExit = (o: Guarding) => {
  const d = readJudged(o, CHECKED_VAULT_REF)
  if (d?.name !== 'Exit') return null
  const [kind, to] = expectTag(d.fields.to, 'array').items, who = expectTag(to, 'bytes').value
  return { vault: id32(d.fields, 'vault'), claim: id32(d.fields, 'claim'), amount: amountOf(d.fields, 'amount'), to: expectTag(kind, 'text').value === 'Ticket' ? { ticket: who } : who }
}
const readDeposit = (o: Guarding) => {
  const d = readJudged(o, CHECKED_VAULT_REF)
  return d?.name !== 'Deposit' ? null : { vault: id32(d.fields, 'vault'), from: id32(d.fields, 'from'), to: id32(d.fields, 'to'), amount: amountOf(d.fields, 'amount') }
}
const said = (name: string, m: { amount: bigint }) => ({ ownership: guarded, datum: wire([name, { ...m, amount: u256ToBytes(m.amount) }]), redeemer: UNIT })
const CHECKED: MessageKind = { ref: CHECKED_VAULT_REF, datumTy: CheckedDatumTy, deposit: m => said('Deposit', m), readDeposit,
  exit: ({ to, ...m }) => said('Exit', { ...m, to: 'ticket' in to ? ['Ticket', to.ticket] : ['Account', to] } as { amount: bigint }) }

/**
 * Open a checked vault at home, for claims on a ledger with these `rules` that need not exist yet. Output 0 is
 * the vault. Its founder then says which claim that is and where that ledger starts (`begin`).
 * Not for real money yet: Spec 07 §7.2 is open, and nobody outside this project has reviewed it.
 */
export function openCheckedVault(t: { resourceId: Uint8Array; away: Side; trust: Uint8Array; rules: LedgerRules; limit: bigint; terms: Omit<CheckedTerms, 'asset'> },
  by: Uint8Array): IntentPlan {
  const v: CheckedVaultTerms = { terms: { ...t.terms, asset: t.resourceId }, claim: null, limit: t.limit, founder: by, closing: null, tip: null,
    away: { logId: t.away.logId, domainIdHash: sha256(utf8(t.away.domainId)), trust: t.trust, era: 0n, rules: rulesHash(t.rules) } }
  return { signers: [by], outputs: [{ ownership: guarded, datum: datumOf(v), redeemer: UNIT }] }
}
const becomes = (object: VersionedObject, v: CheckedVaultTerms, signers: readonly Uint8Array[], more: Partial<IntentPlan> = {}, fuel?: bigint): IntentPlan => ({ signers, ...more,
  inputs: [{ object, redeemer: UNIT, ...(fuel && { fuel }) }, ...(more.inputs ?? [])], outputs: [{ ownership: object.ownership, datum: datumOf(v), successorOf: object, redeemer: UNIT }, ...(more.outputs ?? [])] })
/** Once, by the founder: the claim (`CheckedBridge.claim`), and the state from which steps of the other ledger are checked, its genesis or a later one. Whoever deposits compares both with what they know. */
export function begin(object: VersionedObject, claim: Uint8Array, root: Uint8Array, nowMs: bigint): IntentPlan {
  const v = vaultOf(object)
  return becomes(object, { ...v, claim, tip: { root, post: none, clockMs: nowMs, throughMs: nowMs } }, [v.founder])
}
/** Let a post stand whose time is up: the vault goes by its state from then on. Anyone may. */
export function stand(object: VersionedObject, posted: VersionedObject, by: Uint8Array): IntentPlan {
  const v = vaultOf(object), p = readPost(posted)
  if (!p) throw new TypeError('checked: not a post')
  const { to: root, toMs: clockMs, throughMs } = p.claim
  return becomes(object, { ...v, tip: { root, clockMs, throughMs, post: posted.objectId }, closing: v.closing !== null && v.closing <= throughMs ? null : v.closing }, [by],
    { inputs: [{ object: posted, redeemer: UNIT }], outputs: postBond(posted, p) })
}
/** Have a checked vault believe the committee that the one it believes hands over to (`signHandover`). `by` only carries it. Posts of states the old one signed stand no more. */
export function followCheckedHandover(object: VersionedObject, statements: readonly SignedStatement[], by: Uint8Array): IntentPlan {
  const v = vaultOf(object), { to } = readHandover(statements)
  return becomes(object, { ...v, away: { ...v.away, trust: to, era: v.away.era + 1n } }, [by], { statements }, HANDOVER_FUEL)
}
/** When the last state that stood is `closeMs` old: start closing, as someone with a claim in it (`shows`) or by a deposit one made. */
export function closeChecked(object: VersionedObject, shows: LedgerImport | { deposit: Held }, by: Uint8Array, nowMs: bigint): IntentPlan {
  return becomes(object, { ...vaultOf(object), closing: nowMs }, [by], 'deposit' in shows ? { refs: [shows.deposit] } : { imports: [{ from: shows, to: object }] })
}
const payOut = (object: VersionedObject, amount: bigint, signers: readonly Uint8Array[], from: LedgerImport, more: Partial<IntentPlan>): IntentPlan => {
  const resourceId = vaultOf(object).terms.asset, withdraw = accountOf(object)
  return { signers, refs: [object], withdrawals: [{ principalId: withdraw, resourceId, amount, redeemer: UNIT }], imports: [{ from, to: { withdraw, resourceId } }], ...more }
}
/** Pay an exit that the last state that stood holds, to whom it names. For one made out to a ticket, `ticket` is that, and its holder is paid. `by` only carries it. */
export function payCheckedExit(object: VersionedObject, x: LedgerImport, by: Uint8Array, ticket?: VersionedObject): IntentPlan {
  const m = x.row.kind === 'object' ? readExit(x.row.object) : null, resourceId = vaultOf(object).terms.asset
  if (!m) throw new TypeError('checked: not an exit')
  if (m.to instanceof Uint8Array) return payOut(object, m.amount, [by], x, { outputs: [credit(m.to, { resourceId, amount: m.amount })] })
  if (!ticket || !equalBytes(ticket.objectId, m.to.ticket)) throw new TypeError('checked: another ticket')
  const { input, output, holder } = ticketTo(ticket)
  return payOut(object, m.amount, [by], x, { inputs: [input], outputs: [output, credit(holder, { resourceId, amount: m.amount })] })
}
/** From a closed vault: take what `owner` holds of the claim in its last state, in an account or an object. */
export function takeCheckedClaim(object: VersionedObject, x: LedgerImport, owner: Uint8Array): IntentPlan {
  const v = vaultOf(object), { row } = x
  const amount = row.kind === 'account' ? row.balance : row.kind === 'object' ? row.object.resources.reduce((n, r) => n + (v.claim && equalBytes(r.resourceId, v.claim) && !isUnits(r) ? r.amount : 0n), 0n) : 0n
  return payOut(object, amount, [owner], x, { outputs: [credit(owner, { resourceId: v.terms.asset, amount })] })
}
/** From a closed vault: return a deposit that its last state had not minted, as `proof` shows (`Bridge.unminted`). */
export function returnCheckedDeposit(object: VersionedObject, deposit: VersionedObject, proof: LedgerImport, by: Uint8Array): IntentPlan {
  const m = readDeposit(deposit)
  if (!m) throw new TypeError('checked: not a deposit')
  return payOut(object, m.amount, [by], proof, { inputs: [{ object: deposit, redeemer: UNIT }], outputs: [credit(m.from, { resourceId: vaultOf(object).terms.asset, amount: m.amount })] })
}

/** A bridge whose vault checks the away ledger. Everyone who knows its terms gets the same claim. */
export class CheckedBridge extends Bridge {
  constructor(terms: BridgeTerms) { super(terms, CHECKED) }
  /**
   * Whether a vault is this bridge's, for a ledger with these rules that started from this genesis (its
   * tables root), both as whoever asks knows them. After the first post the vault goes by a later state;
   * give the root the vault began with then, from the ledger's history.
   */
  matchesFrom(object: VersionedObject, rules: LedgerRules, root: Uint8Array): boolean {
    const v = readCheckedVault(object)
    return this.matches(object) && v !== null && equalBytes(v.away.rules, rulesHash(rules)) && v.tip !== null && equalBytes(v.tip.root, root)
  }
  override matches(object: VersionedObject): boolean {
    const v = readCheckedVault(object), { home, away } = this.terms
    return v !== null && equalBytes(object.objectId, home.vault) && equalBytes(v.terms.asset, home.resourceId) && v.claim !== null && equalBytes(v.claim, this.claim.resourceId) &&
      equalBytes(v.away.logId, away.logId) && equalBytes(v.away.domainIdHash, sha256(utf8(away.domainId)))
  }
}
