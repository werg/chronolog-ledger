import { codec, compareBytes, concatBytes, dealPlan, DealPlan, equalBytes, fromHex, Give, Own, ownHash, planId, Want, statementType, toHex, utf8, type Of, type SignedStatement } from '@chronolog-ledger/core'
import type { Sum } from './accounts.js'
import { newContract, signStatement, type Asking, type IntentPlan, type LedgerId, type Moves, type Party, type Signable, type Signer, type Giving, type Contract } from './intent.js'

/**
 * An account about which several decide, or one person's with several devices (`crates/contracts/account`). Its members do anything in its name. They give others
 * rights to take from it within limits, and change who they are, at once or only after a time in which it can be stopped. What they decide and how much a right
 * still allows is proved (`crates/contracts/rights/proof`).
 *
 * A joint account, a board with a treasury, an office, a person who gets back in after losing every device, an escrow with an arbiter, an allowance, a mandate,
 * leave to make some of an asset: they differ only in the rules and rights.
 */
const { amount, flag, id, list, nullable, raw, record, choice, u32, u64 } = codec
/** Somebody by their principal; another account of this program, which has to agree in the same entry (`after`); or an asset, for whoever has some of it (`shows`). */
export const Member = record({ who: id, weight: u64 })
export type Member = Of<typeof Member>
export const Group = record({ members: list(Member), threshold: u64 })
export type Group = Of<typeof Group>
export const AccountRules = record({
  own: Group,
  /** How long a change waits in which it can be stopped. 0: the members change what they like at once. */
  waitMs: u64,
  /** Others who help: with the members they change anything at once, and alone they propose a change. */
  helpers: nullable(Group),
})
export type AccountRules = Of<typeof AccountRules>
export const PendingChange = record({ rules: AccountRules, readyAtMs: u64 })
export type PendingChange = Of<typeof PendingChange>
/** What the holder of a right may take. */
export const RightTerms = record({
  /** Of this asset. Or a name for something else that another program asks an agreement to. */
  of: id,
  /** Null: anybody. */
  holder: nullable(id),
  /** To whom alone. */
  to: nullable(id),
  /** Whether what is taken by it may count as the price of something. If not, every give by it is owed. */
  buys: flag,
  /** Whether it is about making some of the asset, which the account issues, and not about what lies in it. */
  mints: flag,
  total: nullable(amount), once: nullable(amount), period: nullable(record({ ms: u64, amount })),
  fromMs: u64, untilMs: nullable(u64),
  /** How many more times it can be passed on, from one to the next. */
  depth: u32,
  /**
   * That what it lets go may also be reserved: laid in a new account of `program` (`terms`) that only one payee takes from, `to` where the right names one, for
   * `ms` at most (`setAside` with `byRight`). It counts when it is laid, and what comes back to the account gives nothing back to the limits.
   */
  holds: nullable(record({ ms: u64, program: id })),
})
export type RightTerms = Of<typeof RightTerms>
export const Right = record({ tx: id, from: nullable(record({ id, tx: id })), terms: RightTerms, taken: record({ all: amount, period: u64, latest: amount }) })
export type Right = Of<typeof Right>
const NewRight = record({ id, terms: RightTerms })
export type NewRight = Of<typeof NewRight>
/** Something that the account keeps: a document, a list, a name. */
const Note = record({ key: raw, value: nullable(raw) })
/** What an account begins with, and so what its id stands for: whoever takes one for theirs compares that. Whatever came later its members gave. */
export const AccountOpening = record({ rules: AccountRules, rights: list(NewRight), notes: list(Note) })
export type AccountOpening = Of<typeof AccountOpening>
export const AccountWish = choice({
  act: { gives: list(Give), wants: list(Want), rights: list(NewRight), revokes: list(id), notes: list(Note), word: nullable(id) },
  take: { asset: id, right: id, uses: amount, gives: list(Give) },
  pass: { source: id, right: NewRight },
  end: { above: id, right: id },
  join: { members: list(Member) },
  propose: { rules: AccountRules }, stop: {}, finish: {},
  say: { plan: raw, word: id, untilMs: u64 }, unsay: { word: id },
  change: { rules: AccountRules, revokes: list(id), word: nullable(id) },
})
export type AccountWish = Of<typeof AccountWish>

/** A plan that waits, whole, so that each of them sees what it is that they agree to: what the ledger's rules are told of it, and the deal without what isn't there yet. */
export const OpenBody = record({ own: raw, plan: raw })
export type OpenBody = Of<typeof OpenBody>
/** What members said to a plan that waits for others. `body`: an `OpenBody`. */
export const OpenWord = record({ body: raw, said: list(id), untilMs: u64 })
export type OpenWord = Of<typeof OpenWord>

export const WORD_KEY = utf8('word/'), wordKey = (word: Uint8Array) => concatBytes(WORD_KEY, word)
export const RULES_KEY = utf8('rules'), CHANGE_KEY = utf8('change')
export const rightKey = (right: Uint8Array) => concatBytes(utf8('right/'), right), noteKey = (name: string) => utf8('note/' + name)

/** Each with one vote. */
export const group = (threshold: number, ...who: readonly Uint8Array[]): Group => ({ threshold: BigInt(threshold), members: who.map(w => ({ who: w, weight: 1n })) })
export const rules = (own: Group, more: Partial<Omit<AccountRules, 'own'>> = {}): AccountRules => ({ own, waitMs: 0n, helpers: null, ...more })
/** A right to take of `of`. By default whatever its holder likes, for good, and what they take by it pays for nothing (`buys`). */
export const right = (id: Uint8Array, of: Uint8Array, holder: Uint8Array | null, more: Partial<Omit<RightTerms, 'of' | 'holder'>> = {}): NewRight =>
  ({ id, terms: { of, holder, to: null, buys: false, mints: false, total: null, once: null, period: null, fromMs: 0n, untilMs: null, depth: 0, holds: null, ...more } })

export interface Notes { readonly [name: string]: Uint8Array | null }
const notesOf = (notes: Notes = {}) => Object.entries(notes).map(([name, value]) => ({ key: noteKey(name), value }))
/** A new account. Money goes there with a payment to it, before it begins or in the same plan. */
export const newAccount = (program: Uint8Array, own: AccountRules, more: { readonly rights?: readonly NewRight[]; readonly notes?: Notes; readonly salt?: Uint8Array } = {}): Asking => {
  const rights = more.rights ?? [], notes = notesOf(more.notes)
  return newContract(program, AccountOpening.encode({ rules: own, rights, notes }), more.salt)
}
/**
 * Somebody's account: their key is its only member and it begins with nothing else. So its id follows from the key: money goes there before it has begun, and
 * nobody else can have written anything into it (Spec 28 §13.8). `begun`: it stands, so what it is asked doesn't begin it (`LedgerSession.personOf` knows).
 */
export const personOf = (program: Uint8Array, key: Uint8Array, begun = false): Asking => {
  const it = newAccount(program, rules(group(1, key)), { salt: new Uint8Array(32) })
  return begun ? { ...it, first: null } : it
}

/** Who speaks for an account: those who sign now, accounts that are members and themselves agree, and whoever has the unit of a key. */
export interface Speaking {
  readonly signers?: readonly Uint8Array[]
  readonly accounts?: readonly Asking[]
  readonly keys?: readonly (Sum & { readonly holder: Uint8Array })[]
}
const speak = (it: Contract, by: Speaking, input: Asking['input']): Asking => ({ ...it, input, signers: by.signers ?? [], after: by.accounts ?? [],
  shows: (by.keys ?? []).map((k): Giving => ({ from: { owner: k.holder, resourceId: k.resourceId }, amount: 1n, to: k.holder })) })
export interface Decided {
  /** The members agree to the plan one after the other, and what they said lies in the account under this id (`openPlan`). */
  readonly word?: Uint8Array
  readonly rights?: readonly NewRight[]; readonly revokes?: readonly Uint8Array[]; readonly notes?: Notes }
/** The account, on the word of its members: pay from it, sell, set aside. Alone in a plan (`asks`) it does what `more` says, or agrees to the entry. */
export function acting(it: Contract, by: Speaking, more: Decided = {}): Asking {
  const rights = more.rights ?? [], revokes = more.revokes ?? [], notes = notesOf(more.notes)
  return { ...speak(it, by, ({ gives, wants }: Moves) => AccountWish.encode({ kind: 'act', gives, wants, rights, revokes, notes, word: more.word ?? null })), decides: true, capByMoves: true }
}
/**
 * The account, on the word of somebody with a right to take from it, `right`. `uses`: so much of something that isn't an asset, for a program that asks an agreement
 * to it. `buys`: what is taken counts as a payment, for a right that allows that. Otherwise it arrives, and pays for nothing.
 */
export const byRight = (it: Contract, by: Speaking, asset: Uint8Array, right: Uint8Array, more: { readonly uses?: bigint; readonly buys?: boolean } = {}): Asking => ({
  ...speak(it, by, ({ gives, wants }) => {
    if (wants.length) throw new TypeError('account: a right wants nothing')
    return AccountWish.encode({ kind: 'take', asset, right, uses: more.uses ?? 0n, gives })
  }), owes: !more.buys, capByMoves: true,
})
/** What only the account's own members decide (so the account emits `Agrees::Deal` and may take `once.at`). `propose` and `stop` may be called by helpers alone. */
const DECIDED: readonly AccountWish['kind'][] = ['join', 'change']
const alone = (it: Contract, by: Speaking, wish: AccountWish): IntentPlan => ({ asks: [{ ...speak(it, by, AccountWish.encode(wish)), decides: DECIDED.includes(wish.kind), capByMoves: true }] })
/** Give rights, end some, or keep notes. */
export const decide = (it: Contract, by: Speaking, what: Decided): IntentPlan => ({ asks: [acting(it, by, what)] })
/** Pass on part of a right. What is taken by the new one counts for both. */
export const passOn = (it: Contract, by: Speaking, source: Uint8Array, right: NewRight): IntentPlan => alone(it, by, { kind: 'pass', source, right })
/** End a right that came from one's own, which is `above`. */
export const endRight = (it: Contract, by: Speaking, right: Uint8Array, above: Uint8Array): IntentPlan => alone(it, by, { kind: 'end', right, above })
/** More members, at once: a new device. */
export const join = (it: Contract, by: Speaking, ...members: readonly Member[]): IntentPlan => alone(it, by, { kind: 'join', members })
export const propose = (it: Contract, by: Speaking, next: AccountRules): IntentPlan => alone(it, by, { kind: 'propose', rules: next })
export const stop = (it: Contract, by: Speaking): IntentPlan => alone(it, by, { kind: 'stop' })
/** Anybody may, once its time has come. */
export const finish = (it: Contract, who: Uint8Array): IntentPlan => alone(it, { signers: [who] }, { kind: 'finish' })
/** Other rules at once. `word`: where some of them left theirs for it (`openPlan`). Carrying this out drops every open word of the account. */
export const change = (it: Contract, by: Speaking, next: AccountRules, more: { readonly revokes?: readonly Uint8Array[]; readonly word?: Uint8Array } = {}): IntentPlan =>
  alone(it, by, { kind: 'change', rules: next, revokes: more.revokes ?? [], word: more.word ?? null })

/**
 * A plan of an account that its members agree to one after the other, each from their own device and when they like. `plan` acts for the account with a `word`
 * (`acting` or `change`) and carries its own `once`. Whoever agrees leaves their word in the account (`say`), with the plan for the others to look at; the one whose word is
 * enough enters the plan itself (`goesIn`). It takes one entry for each of them. Where all of them can be reached at once, `approve` brings their words along in one.
 */
export interface OpenPlan {
  readonly word: Uint8Array
  /** What everybody signs who still has to, with nobody in it so far. */
  readonly what: Signable
  readonly untilMs: bigint
  /** Who agreed so far. */
  readonly said: readonly Uint8Array[]
}
const nobodyYet = { signers: [], statements: [], shows: 0 }
export const openPlan = (word: Uint8Array, { deal, own }: Signable): OpenPlan => {
  if (deal.validUntilMs === null) throw new RangeError('account: a plan that waits for others has an end')
  return { word, what: { deal: { ...deal, ...nobodyYet }, own }, untilMs: deal.validUntilMs, said: [] }
}
/** What waits in an account, from its state. What can't be read as a plan is left out: nobody can enter it either. */
export const openPlans = (state: ReadonlyMap<string, Uint8Array>): OpenPlan[] => {
  const prefix = toHex(WORD_KEY)
  return [...state].flatMap(([key, value]) => {
    if (!key.startsWith(prefix)) return []
    try {
      const { body, said, untilMs } = OpenWord.decode(value), { own, plan } = OpenBody.decode(body)
      return [{ word: fromHex(key.slice(prefix.length)), what: { deal: { ...DealPlan.decode(plan), ...nobodyYet }, own: Own.decode(own) }, said, untilMs }]
    } catch { return [] }
  })
}
/** One member's word for it, or that of several who sign this. */
export const say = (it: Contract, by: Speaking, { word, what: { deal, own }, untilMs }: OpenPlan): IntentPlan =>
  alone(it, by, { kind: 'say', plan: OpenBody.encode({ own: Own.encode(own), plan: DealPlan.encode(dealPlan(deal)) }), word, untilMs })
/** They don't agree any more. Once its time is over, any member clears it away with this. */
export const unsay = (it: Contract, by: Speaking, word: Uint8Array): IntentPlan => alone(it, by, { kind: 'unsay', word })
/** The plan itself, signed by whoever still has to agree. */
export const goesIn = ({ what: { deal, own } }: OpenPlan, ...signers: readonly Uint8Array[]): Signable => ({ deal: { ...deal, signers: [...signers].sort(compareBytes) }, own })
/** How many votes these people have together. */
export const votesOf = ({ members }: Group, said: readonly Uint8Array[]): bigint => members.reduce((sum, m) => sum + (said.some(s => equalBytes(s, m.who)) ? m.weight : 0n), 0n)

const APPROVAL = statementType('chronolog-ledger/account/approval/v1'), Approval = record({ plan: id })
/** A member's word for just this plan, from whoever isn't there when it goes in. It holds whoever else signs. */
export const approve = (ledger: LedgerId, { deal, own }: Signable, ...signers: readonly Signer[]): SignedStatement => signStatement(ledger, APPROVAL, Approval, { plan: planId(deal, ownHash(own)) }, signers)

export interface EscrowDeal extends Sum { readonly buyer: Uint8Array; readonly seller: Uint8Array; readonly arbiter?: Uint8Array | null; /** From then on it goes back. */ readonly deadlineMs: bigint; readonly document?: Uint8Array }
/** The names of an escrow's rights: who lets the money go where. */
export const ESCROW_RIGHTS = { release: Uint8Array.of(...new Uint8Array(31), 1), award: Uint8Array.of(...new Uint8Array(31), 2), refund: Uint8Array.of(...new Uint8Array(31), 3), expire: Uint8Array.of(...new Uint8Array(31), 4) } as const
/**
 * The buyer's money in an account that only pays it to the seller, on the word of the buyer or of an arbiter, or back: on that of the seller, or anybody's once the
 * time is over. Both together do with it what they like.
 */
export function escrow(program: Uint8Array, from: Party, d: EscrowDeal): IntentPlan {
  const R = ESCROW_RIGHTS, of = d.resourceId, until = { untilMs: d.deadlineMs }, back = { to: d.buyer }, on = { to: d.seller }
  const at = newAccount(program, rules(group(2, d.buyer, d.seller)), { ...d.document && { notes: { document: d.document } }, rights: [right(R.release, of, d.buyer, { ...on, ...until }),
    ...d.arbiter ? [right(R.award, of, d.arbiter, { ...on, ...until })] : [], right(R.refund, of, d.seller, back), right(R.expire, of, null, { ...back, fromMs: d.deadlineMs })] })
  return { asks: [at], gives: [{ from: { owner: from, resourceId: of }, amount: d.amount, to: at }] }
}
