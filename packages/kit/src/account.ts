import { codec, compareBytes, concatBytes, equalBytes, fromHex, Gets, Gives, IntentBody, planId, statementType, toHex, utf8, type Of, type SignedStatement } from '@chronolog-ledger/core'
import type { Sum } from './accounts.js'
import { signStatement, type Asking, type Deal, type IntentPlan, type LedgerId, type Party, type Signer, type Taking, type Thing } from './intent.js'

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
  /** Whether it is about making some of the asset, which the account issues, and not about what lies in it. */
  mints: flag,
  total: nullable(amount), once: nullable(amount), period: nullable(record({ ms: u64, amount })),
  fromMs: u64, untilMs: nullable(u64),
  /** How many more times it can be passed on, from one to the next. */
  depth: u32,
})
export type RightTerms = Of<typeof RightTerms>
/** `agreed`: whether the account's members gave it. Anybody can begin an account for others and write a right of their own into it, so who puts money into one goes by this. */
export const Right = record({ tx: id, from: nullable(record({ id, tx: id })), terms: RightTerms, taken: record({ all: amount, period: u64, latest: amount }), agreed: flag })
export type Right = Of<typeof Right>
const NewRight = record({ id, terms: RightTerms })
export type NewRight = Of<typeof NewRight>
/** Something that the account keeps: a document, a list, a name. */
const Note = record({ key: raw, value: nullable(raw) })
export const AccountWish = choice({
  begin: { rules: AccountRules, rights: list(NewRight), notes: list(Note) },
  act: { gives: list(Gives), wants: list(Gets), rights: list(NewRight), revokes: list(id), notes: list(Note) },
  take: { asset: id, right: id, uses: amount, gives: list(Gives) },
  pass: { source: id, right: NewRight },
  end: { above: id, right: id },
  join: { members: list(Member) },
  propose: { rules: AccountRules }, stop: {}, finish: {},
  say: { plan: raw, word: id, untilMs: u64 }, unsay: { word: id },
  change: { rules: AccountRules, becomes: nullable(id), revokes: list(id) },
})
export type AccountWish = Of<typeof AccountWish>

/** What members said to a plan that waits for others. `body`: the plan's `IntentBody`, without signers and statements. */
export const OpenWord = record({ body: raw, said: list(id), untilMs: u64 })
export type OpenWord = Of<typeof OpenWord>

export const WORD_KEY = utf8('word/'), wordKey = (word: Uint8Array) => concatBytes(WORD_KEY, word)
export const RULES_KEY = utf8('rules'), CHANGE_KEY = utf8('change')
export const rightKey = (right: Uint8Array) => concatBytes(utf8('right/'), right), noteKey = (name: string) => utf8('note/' + name)

/** Each with one vote. */
export const group = (threshold: number, ...who: readonly Uint8Array[]): Group => ({ threshold: BigInt(threshold), members: who.map(w => ({ who: w, weight: 1n })) })
export const rules = (own: Group, more: Partial<Omit<AccountRules, 'own'>> = {}): AccountRules => ({ own, waitMs: 0n, helpers: null, ...more })
/** A right to take of `of`. By default whatever its holder likes, for good. */
export const right = (id: Uint8Array, of: Uint8Array, holder: Uint8Array | null, more: Partial<Omit<RightTerms, 'of' | 'holder'>> = {}): NewRight =>
  ({ id, terms: { of, holder, to: null, mints: false, total: null, once: null, period: null, fromMs: 0n, untilMs: null, depth: 0, ...more } })

export interface Notes { readonly [name: string]: Uint8Array | null }
const notesOf = (notes: Notes = {}) => Object.entries(notes).map(([name, value]) => ({ key: noteKey(name), value }))
/** A new account. Money goes there with a payment to it in the same plan. */
export const newAccount = (program: Uint8Array, own: AccountRules, more: { readonly rights?: readonly NewRight[]; readonly notes?: Notes } = {}): Asking => {
  const rights = more.rights ?? [], notes = notesOf(more.notes)
  return { thing: null, program, input: AccountWish.encode({ kind: 'begin', rules: own, rights, notes }), reads: [RULES_KEY, ...rights.map(r => rightKey(r.id)), ...notes.map(n => n.key)] }
}

/** Who speaks for an account: those who sign now, accounts that are members and themselves agree, and whoever has the unit of a key. */
export interface Speaking {
  readonly signers?: readonly Uint8Array[]
  readonly accounts?: readonly Asking[]
  readonly keys?: readonly (Sum & { readonly holder: Uint8Array })[]
}
const speak = (at: Thing, by: Speaking, reads: readonly Uint8Array[], input: Asking['input']): Asking => ({ ...at, input, reads, signers: by.signers ?? [], after: by.accounts ?? [],
  shows: (by.keys ?? []).map((k): Taking => ({ from: { owner: k.holder, resourceId: k.resourceId }, amount: 1n, to: k.holder, by: k.holder })) })
export interface Decided {
  /** The members agree to the plan one after the other, and what they said lies in the account under this id (`openPlan`). */
  readonly word?: Uint8Array
  readonly rights?: readonly NewRight[]; readonly revokes?: readonly Uint8Array[]; readonly notes?: Notes }
/** The account, on the word of its members: pay from it, sell, set aside. Alone in a plan (`asks`) it does what `more` says, or agrees to the entry. */
export function acting(at: Thing, by: Speaking, more: Decided = {}): Asking {
  const rights = more.rights ?? [], revokes = more.revokes ?? [], notes = notesOf(more.notes)
  return { ...speak(at, by, [RULES_KEY, ...rights.map(r => rightKey(r.id)), ...revokes.map(rightKey), ...notes.map(n => n.key), ...more.word ? [wordKey(more.word)] : []],
    ({ gives, wants }: Deal) => AccountWish.encode({ kind: 'act', gives, wants, rights, revokes, notes })), decides: true }
}
/**
 * The account, on the word of somebody with a right to take from it. `line`: the right and all that it comes from, the nearest first. `uses`: so much of
 * something that isn't an asset, for a program that asks an agreement to it.
 */
export const byRight = (at: Thing, by: Speaking, asset: Uint8Array, line: readonly Uint8Array[], uses = 0n): Asking => speak(at, by, line.map(rightKey), ({ gives, wants }) => {
  if (wants.length) throw new TypeError('account: a right wants nothing')
  return AccountWish.encode({ kind: 'take', asset, right: line[0]!, uses, gives })
})
/** What its members or helpers decide, and not whoever has a right, or anybody. */
const DECIDED: readonly AccountWish['kind'][] = ['join', 'propose', 'stop', 'change']
const alone = (at: Thing, by: Speaking, reads: readonly Uint8Array[], wish: AccountWish, more: IntentPlan = {}): IntentPlan =>
  ({ asks: [{ ...speak(at, by, reads, AccountWish.encode(wish)), decides: DECIDED.includes(wish.kind) }], ...more })
/** Give rights, end some, or keep notes. */
export const decide = (at: Thing, by: Speaking, what: Decided): IntentPlan => ({ asks: [acting(at, by, what)] })
/** Pass on part of a right. What is taken by the new one counts for both. */
export const passOn = (at: Thing, by: Speaking, line: readonly Uint8Array[], right: NewRight): IntentPlan => alone(at, by, [...line, right.id].map(rightKey), { kind: 'pass', source: line[0]!, right })
/** End a right that came from one's own. `line`: from that right up to one's own. */
export const endRight = (at: Thing, by: Speaking, line: readonly Uint8Array[], above: Uint8Array): IntentPlan => alone(at, by, line.map(rightKey), { kind: 'end', right: line[0]!, above })
/** More members, at once: a new device. */
export const join = (at: Thing, by: Speaking, ...members: readonly Member[]): IntentPlan => alone(at, by, [RULES_KEY], { kind: 'join', members })
const changing = [RULES_KEY, CHANGE_KEY]
export const propose = (at: Thing, by: Speaking, next: AccountRules): IntentPlan => alone(at, by, changing, { kind: 'propose', rules: next })
export const stop = (at: Thing, by: Speaking): IntentPlan => alone(at, by, changing, { kind: 'stop' })
/** Anybody may, once its time has come. */
export const finish = (at: Thing, who: Uint8Array): IntentPlan => alone(at, { signers: [who] }, changing, { kind: 'finish' })
/** Other rules at once. `program`: another one that it has from now on, in its bytes, with the name they have. */
export const change = (at: Thing, by: Speaking, next: AccountRules, more: { readonly revokes?: readonly Uint8Array[]; readonly program?: { readonly id: Uint8Array; readonly bytes: Uint8Array } } = {}): IntentPlan => {
  const revokes = more.revokes ?? []
  return alone(at, by, [...changing, ...revokes.map(rightKey)], { kind: 'change', rules: next, becomes: more.program?.id ?? null, revokes }, more.program && { programs: [more.program.bytes] })
}

/**
 * A plan of an account that its members agree to one after the other, each from their own device and when they like. `plan` acts for the account with a `word`
 * (`acting`) and carries its own `once`. Whoever agrees leaves their word in the account (`say`), with the plan for the others to look at; the one whose word is
 * enough enters the plan itself (`goesIn`). It takes one entry for each of them. Where all of them can be reached at once, `approve` brings their words along in one.
 */
export interface OpenPlan { readonly word: Uint8Array; readonly body: IntentBody; readonly untilMs: bigint; /** Who agreed so far. */ readonly said: readonly Uint8Array[] }
/** What such a plan is written down as: nobody signs it yet. */
const bare = (body: IntentBody): IntentBody => ({ ...body, signers: [], statements: [], shows: 0 })
export const openPlan = (word: Uint8Array, drawn: IntentBody): OpenPlan => {
  if (drawn.validUntilMs === null) throw new RangeError('account: a plan that waits for others has an end')
  return { word, body: bare(drawn), untilMs: drawn.validUntilMs, said: [] }
}
/** What waits in an account, from its state. What can't be read as a plan is left out: nobody can enter it either. */
export const openPlans = (state: ReadonlyMap<string, Uint8Array>): OpenPlan[] => {
  const prefix = toHex(WORD_KEY)
  return [...state].flatMap(([key, value]) => {
    if (!key.startsWith(prefix)) return []
    try {
      const { body, said, untilMs } = OpenWord.decode(value)
      return [{ word: fromHex(key.slice(prefix.length)), body: IntentBody.decode(body), said, untilMs }]
    } catch { return [] }
  })
}
/** One member's word for it, or that of several who sign this. */
export const say = (at: Thing, by: Speaking, open: OpenPlan): IntentPlan =>
  alone(at, by, [RULES_KEY, wordKey(open.word)], { kind: 'say', plan: IntentBody.encode(open.body), word: open.word, untilMs: open.untilMs })
/** They don't agree any more. Once its time is over, any member clears it away with this. */
export const unsay = (at: Thing, by: Speaking, word: Uint8Array): IntentPlan => alone(at, by, [RULES_KEY, wordKey(word)], { kind: 'unsay', word })
/** The plan itself, signed by whoever still has to agree. */
export const goesIn = (open: OpenPlan, ...signers: readonly Uint8Array[]): IntentBody => ({ ...open.body, signers: [...signers].sort(compareBytes) })
/** How many votes these people have together. */
export const votesOf = ({ members }: Group, said: readonly Uint8Array[]): bigint => members.reduce((sum, m) => sum + (said.some(s => equalBytes(s, m.who)) ? m.weight : 0n), 0n)

const APPROVAL = statementType('chronolog-ledger/account/approval/v1'), Approval = record({ plan: id })
/** A member's word for just this plan, from whoever isn't there when it goes in. It holds whoever else signs. */
export const approve = (ledger: LedgerId, body: IntentBody, ...signers: readonly Signer[]): SignedStatement => signStatement(ledger, APPROVAL, Approval, { plan: planId(body) }, signers)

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
  return { asks: [at], takes: [{ from: { owner: d.buyer, resourceId: of }, amount: d.amount, to: at, by: from }] }
}
