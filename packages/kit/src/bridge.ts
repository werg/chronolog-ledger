import {
  balanceRowPath, codec, concatBytes, equalBytes, stateRowPath, toHex, utf8,
  type Of, type ShownPart,
} from '@chronolog-ledger/core'
import type { Speaking } from './account.js'
import { accountOf } from './accounts.js'
import { asset, assetOf, type Asset } from './assets.js'
import type { Asking, IntentPlan, LedgerId, Party, Thing } from './intent.js'

/**
 * An asset of one ledger used on another, such as a public ledger's money on a private one. At home a vault (`crates/contracts/vault`) keeps what people deposit, and
 * away as much of a claim goes about (`crates/contracts/claims`). Claims that are given back away are paid at home. Each side writes what happened into a row of its
 * own state, and the other goes by that once Chronolog shows it (`docs/SHOWN.md`). Anybody may carry it: it pays only whom it names, once.
 *
 * All claims that can ever be are made when it begins, as many as the vault may hold, and the contract has them. So nobody makes any later, not even their issuer.
 *
 * In which order they begin: the vault, the claims that name it, and last the vault's founder says which claims it answers for. Until then nobody can deposit.
 * Whoever deposits looks at both first (`isBridge`), and at whose word for the other ledger each of them takes.
 *
 * Whose word: a Chronolog source on the reading domain (`bridgeSource`, defaulting to `stronger: 'stop'` so a forced signer replacement halts the bridge instead of
 * following), or a thing on the same ledger (such as `watch`, which checks every step). Signer changes follow Chronolog's own `source/<name>` step chain.
 *
 * The way out, when the other ledger goes silent, is in the vault's own text. On a closed vault, `of: null` (nobody's word) is accepted against the last known root.
 */
const { amount, choice, domainId, id, nullable, record, str, u64 } = codec
/** A state of another ledger. */
export const ShownState = record({ root: id, throughMs: u64 })
export type ShownState = Of<typeof ShownState>
export const Word = choice({
  /** A Chronolog source configured on this domain (`setSource`). */
  source: { name: str },
  /** A thing on this ledger (such as `watch`) that keeps the standing state under `STANDS_KEY`. */
  thing: { thing: id },
})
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
const VaultWish = choice({
  begin: { peer: Peer, asset: id, limit: amount, waitMs: u64, founder: id }, answer: { claims: Claims }, deposit: { name: id, payee: id, amount, refund: id },
  arrived: { name: id }, pay: { name: id }, close: {}, show: {}, leave: { payee: id, principal: id }, return: { name: id },
})
const ClaimsWish = choice({ begin: { peer: Peer, asset: id, limit: amount, vault: id }, enter: { name: id }, leave: { name: id, payee: id, amount }, paid: { name: id } })
export const VAULT_KEY = utf8('vault'), CLAIMS_KEY = utf8('claims'), STANDS_KEY = utf8('stands')
export const inKey = (name: Uint8Array) => concatBytes(utf8('in/'), name)
export const outKey = (name: Uint8Array) => concatBytes(utf8('out/'), name)
export const leftKey = (principal: Uint8Array) => concatBytes(utf8('left/'), principal)
export const BRIDGE_ERRORS: Readonly<Record<number, string>> = { 1: 'bridge:not_named', 2: 'bridge:malformed', 3: 'bridge:not_known', 4: 'bridge:not_open', 5: 'bridge:not_closed', 6: 'bridge:too_much', 7: 'bridge:not_yours', 8: 'bridge:other_row' }

/**
 * 32 random bytes naming one deposit or exit.
 * In a private domain, Chronolog's shown-row marks are plain hashes of `(taker, source, path, leaf)`, so random 32-byte names prevent guessing which deposit or exit was taken.
 */
export const randomBridgeName = (): Uint8Array => crypto.getRandomValues(new Uint8Array(32))

export const peerOf = (ledger: LedgerId, by: Word): Peer => ({ log: ledger.logId, domain: ledger.domainId, by })
export const sourceBy = (name: string): Word => ({ kind: 'source', name })

/**
 * Default Chronolog `setSource` rule for a bridge peer (`docs/SHOWN.md` §4).
 * Defaults to `stronger: 'stop'` (Chronolog's own default is `'follow'`), so a forced signer replacement halts the bridge and lets the vault close cleanly instead of silently following new signers.
 */
export function bridgeSource(
  ledger: LedgerId,
  options: {
    readonly need?: readonly [number, number] | null
    readonly who?: readonly string[] | null
    readonly old?: number | null
    readonly age?: number | null
    readonly stronger?: 'stop' | 'follow'
    readonly from?: { readonly number: number; readonly hash: string } | null
  } = {},
) {
  return {
    logId: toHex(ledger.logId),
    domain: ledger.domainId,
    at: [['tree']] as readonly (readonly string[])[],
    need: options.need ?? null,
    who: options.who ?? null,
    sample: null,
    old: options.old ?? null,
    age: options.age ?? null,
    stronger: options.stronger ?? 'stop',
    from: options.from ?? null,
  } as const
}

/** Where rows of a bridge stand in the state tree of the log whose ledger is at `domain`. */
export const depositRowPath = (domain: string, vault: Uint8Array, name: Uint8Array) => stateRowPath(domain, vault, inKey(name))
export const exitRowPath = (domain: string, claims: Uint8Array, name: Uint8Array) => stateRowPath(domain, claims, outKey(name))
export const enteredRowPath = (domain: string, claims: Uint8Array, name: Uint8Array) => stateRowPath(domain, claims, inKey(name))
export const paidRowPath = (domain: string, vault: Uint8Array, name: Uint8Array) => stateRowPath(domain, vault, outKey(name))
export const claimBalancePath = (domain: string, principal: Uint8Array, claimAssetId: Uint8Array) => balanceRowPath(domain, principal, claimAssetId)

/** What a thing has to be shown to go by a state of the other ledger. */
const seeing = ({ by }: Peer) => by.kind === 'thing' ? [{ at: by.thing, key: STANDS_KEY }] : []
const withShown = (to: Asking, shown?: ShownPart | null): IntentPlan => ({ asks: [to], ...(shown ? { shown: [shown] } : {}) })

/* At home */

/** `waitMs`: how long the other ledger may be silent once somebody starts to close it. */
export const newVault = (program: Uint8Array, t: { readonly peer: Peer; readonly asset: Uint8Array; readonly limit: bigint; readonly waitMs: bigint; readonly founder: Uint8Array }): Asking =>
  ({ thing: null, program, input: VaultWish.encode({ kind: 'begin', ...t }), reads: [VAULT_KEY] })
const vaultAsk = (at: Thing, v: VaultBook, wish: Of<typeof VaultWish>, more: Partial<Asking> = {}): Asking =>
  ({ ...at, input: VaultWish.encode(wish), ...more, reads: [VAULT_KEY, ...seeing(v.peer), ...more.reads ?? []] })
const paying = (at: Thing, v: VaultBook, to: Uint8Array): Partial<Asking> => ({ rows: [{ owner: at.thing, resourceId: v.asset }], pays: [{ of: v.asset, to }] })
/** Once, on the word of its founder: the claims it answers for. */
export const answerFor = (at: Thing, v: VaultBook, claims: Claims, by: Speaking): IntentPlan => ({ asks: [vaultAsk(at, v, { kind: 'answer', claims }, { signers: by.signers ?? [], after: by.accounts ?? [] })] })
/** Pay into it, for `to` over there. `name`: 32 random bytes not used before (`randomBridgeName`). Should it never arrive, `back` has it again, by default whoever paid. */
export function deposit(at: Thing, v: VaultBook, d: { readonly name?: Uint8Array; readonly from: Party; readonly to: Uint8Array; readonly amount: bigint; readonly back?: Uint8Array }): IntentPlan {
  const name = d.name ?? randomBridgeName()
  const ask = vaultAsk(at, v, { kind: 'deposit', name, payee: d.to, amount: d.amount, refund: d.back ?? accountOf(d.from) }, { reads: [inKey(name)], rows: [{ owner: at.thing, resourceId: v.asset }] })
  return { asks: [ask], takes: [{ from: { owner: accountOf(d.from), resourceId: v.asset }, amount: d.amount, to: at.thing, by: d.from }] }
}
/** Pay what somebody left with over there (`exitRowPath`), to whom it names. */
export const payExit = (at: Thing, v: VaultBook, name: Uint8Array, to: Uint8Array, shown?: ShownPart): IntentPlan =>
  withShown(vaultAsk(at, v, { kind: 'pay', name }, { ...paying(at, v, to), reads: [outKey(name)] }), shown)
/** A deposit arrived over there (`enteredRowPath`), so its row goes. Anybody can do that. What stays for good is the mark over there, so its name is used up. */
export const arrived = (at: Thing, v: VaultBook, name: Uint8Array, shown?: ShownPart): IntentPlan => withShown(vaultAsk(at, v, { kind: 'arrived', name }, { reads: [inKey(name)] }), shown)
/** Start closing it. Anybody can, and anybody can show that the other ledger is alive. */
export const closeVault = (at: Thing, v: VaultBook): IntentPlan => ({ asks: [vaultAsk(at, v, { kind: 'close' })] })
/** Show it a later state, by any shown part from its peer (even with an empty row list). */
export const showState = (at: Thing, v: VaultBook, shown?: ShownPart): IntentPlan => withShown(vaultAsk(at, v, { kind: 'show' }), shown)
/** Once it is closed: what `principal` has of the claim in its last state (`claimBalancePath`), on their word. */
export const takeClaim = (at: Thing, v: VaultBook, principal: Uint8Array, to: Uint8Array, by: Speaking, shown?: ShownPart): IntentPlan =>
  withShown(vaultAsk(at, v, { kind: 'leave', payee: to, principal }, { ...paying(at, v, to), reads: [leftKey(principal)], signers: by.signers ?? [], after: by.accounts ?? [] }), shown)
/** Once it is closed: a deposit that never arrived, as its last state shows (`enteredRowPath` absent), goes back. Without one that it was shown, nothing has to be. */
export function returnDeposit(at: Thing, v: VaultBook, name: Uint8Array, d: Deposit, shown: ShownPart | null = null): IntentPlan {
  const ask = vaultAsk(at, v, { kind: 'return', name }, { ...paying(at, v, d.back), reads: [inKey(name)] })
  return withShown(ask, shown)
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
/** Let deposit `name` in (`depositRowPath`), for whom it names. */
export const enterClaims = (at: Thing, b: ClaimsBook, name: Uint8Array, to: Uint8Array, shown?: ShownPart): IntentPlan =>
  withShown(claimsAsk(at, b, { kind: 'enter', name }, { reads: [inKey(name)], rows: [{ owner: at.thing, resourceId: b.asset }], pays: [{ of: b.asset, to }] }), shown)
/** Give claims back, for `to` to be paid at home: somebody there, or an account that was opened there for this and can be sold meanwhile. */
export function leaveClaims(at: Thing, b: ClaimsBook, e: { readonly name?: Uint8Array; readonly from: Party; readonly to: Uint8Array; readonly amount: bigint }): IntentPlan {
  const name = e.name ?? randomBridgeName()
  return { asks: [claimsAsk(at, b, { kind: 'leave', name, payee: e.to, amount: e.amount }, { reads: [outKey(name)] })], takes: [{ from: { owner: accountOf(e.from), resourceId: b.asset }, amount: e.amount, to: at.thing, by: e.from }] }
}

/** The vault has paid what somebody left with (`paidRowPath`), so its row goes. Anybody can do that. The mark at home stays, so its name is used up. */
export const exitPaid = (at: Thing, b: ClaimsBook, name: Uint8Array, shown?: ShownPart): IntentPlan => withShown(claimsAsk(at, b, { kind: 'paid', name }, { reads: [outKey(name)] }), shown)

/** Whether these two are the ends of one bridge. Whose word each takes is for whoever asks to look at. */
export const isBridge = (home: LedgerId & { readonly vault: Uint8Array; readonly book: VaultBook }, away: LedgerId & { readonly claims: Uint8Array; readonly book: ClaimsBook }): boolean => {
  const knows = (p: Peer, l: LedgerId) => equalBytes(p.log, l.logId) && p.domain === l.domainId, c = home.book.claims
  return !!c && equalBytes(c.thing, away.claims) && equalBytes(c.asset, away.book.asset) && equalBytes(away.book.vault, home.vault) && knows(home.book.peer, away) && knows(away.book.peer, home)
}
