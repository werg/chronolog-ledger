import { codec, committeeConfigHash, concatBytes, equalBytes, importId, utf8, type CommitteeConfig, type ImportedRow, type LedgerImport, type Of } from '@chronolog-ledger/core'
import { noteKey, type Decided, type Speaking } from './account.js'
import { accountOf } from './accounts.js'
import { asset, assetOf, type Asset } from './assets.js'
import type { Asking, IntentPlan, LedgerId, Party, Thing } from './intent.js'

/**
 * An asset of one ledger used on another, such as a public ledger's money on a private one. At home a vault (`crates/contracts/vault`) keeps what people deposit, and
 * away as much of a claim goes about (`crates/contracts/claims`). Claims that are given back away are paid at home. Each side writes what happened into a row of its
 * own state, and the other goes by that once it is shown (`depositRow`, `exitRow`). Anybody may carry it: it pays only whom it names, once.
 *
 * All claims that can ever be are made when it begins, as many as the vault may hold, and the contract has them. So nobody makes any later, not even their issuer.
 *
 * In which order they begin: the vault, the claims that name it, and last the vault's founder says which claims it answers for. Until then nobody can deposit.
 * Whoever deposits looks at both first (`isBridge`), and at whose word for the other ledger each of them takes.
 *
 * Whose word. A committee's: it can take what is in the vaults that trust it, and nothing else. It is followed by another when an account of the other ledger, the
 * `keeper`, says so, in which the members decide (`handOver`). Then nothing else counts that the old one ever signed, even with its keys leaked, but the state that
 * showed this. Or that of a thing on the same ledger, such as one that lets others check each step.
 *
 * The way out, when the other ledger goes silent, is in the vault's own text.
 */
const { amount, choice, domainId, id, nullable, record, u64 } = codec
/** A state of another ledger. */
export const ShownState = record({ root: id, throughMs: u64 })
export type ShownState = Of<typeof ShownState>
export const Word = choice({ signed: { trust: id, /** The last state of the committee before. */ since: nullable(ShownState), keeper: nullable(id) }, thing: { thing: id } })
export type Word = Of<typeof Word>
export const Peer = record({ log: id, domain: domainId, by: Word })
export type Peer = Of<typeof Peer>
export const Claims = record({ asset: id, thing: id })
export type Claims = Of<typeof Claims>
export const VaultBook = record({ peer: Peer, asset: id, limit: amount, claims: nullable(Claims), latest: nullable(ShownState), waitMs: u64, closing: nullable(u64), founder: id })
export type VaultBook = Of<typeof VaultBook>
export const ClaimsBook = record({ peer: Peer, asset: id, vault: id })
export type ClaimsBook = Of<typeof ClaimsBook>
export const Deposit = record({ to: id, back: id, amount })
export type Deposit = Of<typeof Deposit>
export const Exit = record({ to: id, amount })
export type Exit = Of<typeof Exit>
/** Who signs for a ledger from now on. The number makes each say something new, so that one can come back. */
export const NextCommittee = record({ number: u64, committee: id })
const VaultWish = choice({
  begin: { peer: Peer, asset: id, limit: amount, waitMs: u64, founder: id }, answer: { claims: Claims }, deposit: { name: id, payee: id, amount, refund: id },
  pay: {}, follow: {}, close: {}, show: {}, leave: { payee: id }, return: { name: id },
})
const ClaimsWish = choice({ begin: { peer: Peer, asset: id, limit: amount, vault: id }, enter: {}, leave: { name: id, payee: id, amount }, follow: {} })
export const VAULT_KEY = utf8('vault'), CLAIMS_KEY = utf8('claims'), STANDS_KEY = utf8('stands')
export const inKey = (name: Uint8Array) => concatBytes(utf8('in/'), name), outKey = (name: Uint8Array) => concatBytes(utf8('out/'), name)
export const BRIDGE_ERRORS: Readonly<Record<number, string>> = { 1: 'bridge:not_named', 2: 'bridge:malformed', 3: 'bridge:not_known', 4: 'bridge:not_open', 5: 'bridge:not_closed', 6: 'bridge:too_much', 7: 'bridge:not_yours', 8: 'bridge:other_row' }

export const peerOf = (ledger: LedgerId, by: Word): Peer => ({ log: ledger.logId, domain: ledger.domainId, by })
export const signedBy = (committee: CommitteeConfig, keeper: Uint8Array | null = null): Word => ({ kind: 'signed', trust: committeeConfigHash(committee), since: null, keeper })
/** For the `keeper`'s members to decide (`decide`): this committee signs from now on. `number`: how many did before it. The last state the old one signs has to have this in it. */
export const handOver = (to: CommitteeConfig, number: bigint): Decided => ({ notes: { committee: NextCommittee.encode({ number, committee: committeeConfigHash(to) }) } })
export const committeeRow = (keeper: Uint8Array, value: Uint8Array): ImportedRow => ({ kind: 'state', thing: keeper, rowKey: noteKey('committee'), value })

/** What a thing has to be shown to go by a state of the other ledger. */
const seeing = ({ by }: Peer) => by.kind === 'thing' ? [{ at: by.thing, key: STANDS_KEY }] : []
const bring = (from: LedgerImport, to: Asking, more: Partial<IntentPlan> = {}): IntentPlan => ({ asks: [to], imports: [{ from, to }], ...more })
const said = (x: LedgerImport, of: string): Uint8Array => {
  if (x.row.kind !== 'state' || !equalBytes(x.row.rowKey.slice(0, of.length), utf8(of))) throw new TypeError('bridge: another row')
  return x.row.value
}

/* At home */

/** What the other ledger is shown of a deposit. */
export const depositRow = (vault: Uint8Array, name: Uint8Array, d: Deposit): ImportedRow => ({ kind: 'state', thing: vault, rowKey: inKey(name), value: Deposit.encode(d) })
/** `waitMs`: how long the other ledger may be silent once somebody starts to close it. */
export const newVault = (program: Uint8Array, t: { readonly peer: Peer; readonly asset: Uint8Array; readonly limit: bigint; readonly waitMs: bigint; readonly founder: Uint8Array }): Asking =>
  ({ thing: null, program, input: VaultWish.encode({ kind: 'begin', ...t }), reads: [VAULT_KEY] })
const vaultAsk = (at: Thing, v: VaultBook, wish: Of<typeof VaultWish>, more: Partial<Asking> = {}): Asking =>
  ({ ...at, input: VaultWish.encode(wish), ...more, reads: [VAULT_KEY, ...seeing(v.peer), ...more.reads ?? []] })
const paying = (at: Thing, v: VaultBook, to: Uint8Array): Partial<Asking> => ({ rows: [{ owner: at.thing, resourceId: v.asset }], pays: [{ of: v.asset, to }] })
/** Once, on the word of its founder: the claims it answers for. */
export const answerFor = (at: Thing, v: VaultBook, claims: Claims, by: Speaking): IntentPlan => ({ asks: [vaultAsk(at, v, { kind: 'answer', claims }, { signers: by.signers ?? [], after: by.accounts ?? [] })] })
/** Pay into it, for `to` over there. `name`: 32 bytes that nobody took before. Should it never arrive, `back` has it again, by default whoever paid. */
export function deposit(at: Thing, v: VaultBook, d: { readonly name: Uint8Array; readonly from: Party; readonly to: Uint8Array; readonly amount: bigint; readonly back?: Uint8Array }): IntentPlan {
  const ask = vaultAsk(at, v, { kind: 'deposit', name: d.name, payee: d.to, amount: d.amount, refund: d.back ?? accountOf(d.from) }, { reads: [inKey(d.name)], rows: [{ owner: at.thing, resourceId: v.asset }] })
  return { asks: [ask], takes: [{ from: { owner: accountOf(d.from), resourceId: v.asset }, amount: d.amount, to: at.thing, by: d.from }] }
}
/** Pay what somebody left with over there (`exitRow`), to whom it names. */
export const payExit = (at: Thing, v: VaultBook, x: LedgerImport): IntentPlan => bring(x, vaultAsk(at, v, { kind: 'pay' }, paying(at, v, Exit.decode(said(x, 'out/')).to)))
/** The committee it believes says who signs next (`committeeRow`). */
export const followVault = (at: Thing, v: VaultBook, x: LedgerImport): IntentPlan => bring(x, vaultAsk(at, v, { kind: 'follow' }))
/** Start closing it. Anybody can, and anybody can show that the other ledger is alive. */
export const closeVault = (at: Thing, v: VaultBook): IntentPlan => ({ asks: [vaultAsk(at, v, { kind: 'close' })] })
/** Show it a later state, by anything of that. What an account holds or that something is missing will always do; a row of state does once. */
export const showState = (at: Thing, v: VaultBook, x: LedgerImport): IntentPlan => bring(x, vaultAsk(at, v, { kind: 'show' }))
/** Once it is closed: what somebody has of the claim in its last state, on their word. */
export const takeClaim = (at: Thing, v: VaultBook, x: LedgerImport, to: Uint8Array, by: Speaking): IntentPlan =>
  bring(x, vaultAsk(at, v, { kind: 'leave', payee: to }, { ...paying(at, v, to), signers: by.signers ?? [], after: by.accounts ?? [] }))
/** The row that is missing over there while a deposit has not arrived. */
export function missingRow(home: LedgerId, at: Thing, claims: Claims, name: Uint8Array, d: Deposit): ImportedRow {
  return { kind: 'unused', actor: claims.thing, importId: importId(home.logId, home.domainId, depositRow(at.thing, name, d), 0n) }
}
/** Once it is closed: a deposit that never arrived, as its last state shows (`missingRow`), goes back. Without one that it was shown, nothing has to be. */
export function returnDeposit(at: Thing, v: VaultBook, name: Uint8Array, d: Deposit, x: LedgerImport | null): IntentPlan {
  const ask = vaultAsk(at, v, { kind: 'return', name }, { ...paying(at, v, d.back), reads: [inKey(name)] })
  return x ? bring(x, ask) : { asks: [ask] }
}

/* Away */

/** All claims there can be: as many as the vault may hold. */
export const claimAsset = (ledger: LedgerId, issuer: Uint8Array, t: { readonly name: string; readonly decimals?: number; readonly limit: bigint }): Asset =>
  assetOf({ ...asset(ledger, issuer, { name: t.name, supply: 'fixed', ...t.decimals === undefined ? {} : { decimals: t.decimals } }).definition, maxSupply: t.limit })
/** Begin with a claim that `by` defines in the same plan and has no more power over. */
export function beginClaims(program: Uint8Array, claim: Asset, t: { readonly peer: Peer; readonly vault: Uint8Array }, by: Party): IntentPlan {
  const limit = claim.definition.maxSupply!, at: Asking = { thing: null, program, input: ClaimsWish.encode({ kind: 'begin', ...t, asset: claim.resourceId, limit }), reads: [CLAIMS_KEY] }
  return { asks: [at], definitions: [claim.definition], takes: [{ from: { supply: claim.resourceId }, amount: limit, to: at, by }] }
}
const claimsAsk = (at: Thing, b: ClaimsBook, wish: Of<typeof ClaimsWish>, more: Partial<Asking> = {}): Asking => ({ ...at, input: ClaimsWish.encode(wish), ...more, reads: [CLAIMS_KEY, ...seeing(b.peer), ...more.reads ?? []] })
/** Let a deposit in (`depositRow`), for whom it names. */
export const enterClaims = (at: Thing, b: ClaimsBook, x: LedgerImport): IntentPlan =>
  bring(x, claimsAsk(at, b, { kind: 'enter' }, { rows: [{ owner: at.thing, resourceId: b.asset }], pays: [{ of: b.asset, to: Deposit.decode(said(x, 'in/')).to }] }))
/** Give claims back, for `to` to be paid at home: somebody there, or an account that was opened there for this and can be sold meanwhile. */
export const leaveClaims = (at: Thing, b: ClaimsBook, e: { readonly name: Uint8Array; readonly from: Party; readonly to: Uint8Array; readonly amount: bigint }): IntentPlan =>
  ({ asks: [claimsAsk(at, b, { kind: 'leave', name: e.name, payee: e.to, amount: e.amount }, { reads: [outKey(e.name)] })], takes: [{ from: { owner: accountOf(e.from), resourceId: b.asset }, amount: e.amount, to: at.thing, by: e.from }] })
export const exitRow = (claims: Uint8Array, name: Uint8Array, e: Exit): ImportedRow => ({ kind: 'state', thing: claims, rowKey: outKey(name), value: Exit.encode(e) })
export const followClaims = (at: Thing, b: ClaimsBook, x: LedgerImport): IntentPlan => bring(x, claimsAsk(at, b, { kind: 'follow' }))

/** Whether these two are the ends of one bridge. Whose word each takes is for whoever asks to look at. */
export const isBridge = (home: LedgerId & { readonly vault: Uint8Array; readonly book: VaultBook }, away: LedgerId & { readonly claims: Uint8Array; readonly book: ClaimsBook }): boolean => {
  const knows = (p: Peer, l: LedgerId) => equalBytes(p.log, l.logId) && p.domain === l.domainId, c = home.book.claims
  return !!c && equalBytes(c.thing, away.claims) && equalBytes(c.asset, away.book.asset) && equalBytes(away.book.vault, home.vault) && knows(home.book.peer, away) && knows(away.book.peer, home)
}
