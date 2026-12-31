import { codec, statementType, utf8, type Of, type SignedStatement } from '@chronolog-ledger/core'
import { accountOf, newContract, signStatement, type Asking, type Contract, type IntentPlan, type LedgerId, type Party, type Signer, type Speaking } from '@chronolog-ledger/kit'

/**
 * A fund's money, for which somebody's strategy trades (`crates/examples/fund`). The strategy is a program of its own below the fund: it says what whoever brings something
 * gets. Whom the fund pays and who may take money out is the fund's. It can name a law that every strategy has to keep, and who checks that (`docs/RATTLE.md`).
 */
const { choice, flag, id, list, nullable, record, u32, u64 } = codec
/** What a strategy has to keep (Chronolog's `lawId`), and who says whether it does: more than `liars` of the `checkers`, which are in order. Empty `checkers` with `liars: 0` defers to Chronolog's authority `shown` register (`state.law_shown`, C5). */
export const FundLaw = record({ law: id, liars: u32, checkers: list(id) })
export type FundLaw = Of<typeof FundLaw>
/** A law checked by Chronolog's authority `shown` register (`state.law_shown` + C5 child-topic enforcement). */
export const authorityLaw = (law: Uint8Array): FundLaw => ({ law, liars: 0, checkers: [] })
/** One runtime-tested `'answer'` law attached to a strategy topic via C5 part 3 (`begins.tested`). */
export const TestedLawSpec = record({ law: nullable(id), module: id })
export type TestedLawSpec = Of<typeof TestedLawSpec>
/** `of`: what the law calls ku, and corn. `owner`: who may take money out and choose the strategy, a person or an account about which several decide. */
export const FundTerms = record({ of: list(id), law: nullable(FundLaw), owner: id })
export type FundTerms = Of<typeof FundTerms>
/** What a fund begins with, and so what its id stands for. */
export const FundOpening = record({ terms: FundTerms })
const FundWish = choice({
  put: { side: u32, amount: u64 }, deal: { note: u64, side: u32, least: u64, payee: id, units: u32, brings: u64, program: id }, withdraw: { side: u32, payee: id, amount: u64 },
  trades: { begins: flag, program: id }, tradesUnder: { laws: list(id), begins: flag, tested: list(TestedLawSpec), program: id }, under: { under: nullable(FundLaw) }, stop: { program: id },
})
export const FUND_KEY = utf8('fund')

const asked = (at: Contract, wish: Of<typeof FundWish>, more: Partial<Asking> = {}): Asking => ({ ...at, input: FundWish.encode(wish), ...more })
const wordOf = (by: Speaking): Partial<Asking> => ({ signers: by.signers ?? [], after: by.accounts ?? [] })
const mine = (at: Contract, terms: FundTerms) => terms.of.map(resourceId => ({ owner: at.at, resourceId }))

export const newFund = (program: Uint8Array, terms: FundTerms, by: Uint8Array): IntentPlan => ({ asks: [newContract(program, FundOpening.encode({ terms }))], signers: [by] })
/**
 * Money for the fund to trade with: `amount` of one asset, paid in by `from` in the same entry, or, with `from` null, money that somebody sent it before. What
 * it wasn't asked to count, it doesn't trade with.
 */
export const putIntoFund = (at: Contract, terms: FundTerms, from: Party | null, side: 0 | 1, amount: bigint): IntentPlan =>
  ({ asks: [asked(at, { kind: 'put', side, amount }, { from: [mine(at, terms)[side]!] })], gives: from ? [{ from: { owner: from, resourceId: terms.of[side]! }, amount, to: at.at }] : [] })
/** Have this strategy trade. `begins`: for the first time in this fund. `word`: of the fund's checkers (`keepsLaw`), if it has a law. */
export const letTrade = (at: Contract, by: Speaking, program: Uint8Array, { begins = true, word }: { readonly begins?: boolean; readonly word?: SignedStatement } = {}): IntentPlan =>
  ({ asks: [asked(at, { kind: 'trades', begins, program }, { ...wordOf(by), content: begins ? [program] : [] })], statements: word ? [word] : [] })
/** Have this strategy trade under Chronolog C5 child-topic `laws` and/or runtime-`tested` `'answer'` laws. */
export const letTradeUnder = (
  at: Contract,
  by: Speaking,
  program: Uint8Array,
  { begins = true, laws = [], tested = [], word }: {
    readonly begins?: boolean
    readonly laws?: readonly Uint8Array[]
    readonly tested?: readonly TestedLawSpec[]
    readonly word?: SignedStatement
  } = {},
): IntentPlan => ({
  asks: [asked(at, { kind: 'tradesUnder', begins, laws: [...laws], tested: [...tested], program }, {
    ...wordOf(by),
    content: [...(begins ? [program] : []), ...tested.map(t => t.module)],
  })],
  statements: word ? [word] : [],
})
/** Another law from now on, or none. Nothing trades until a strategy is chosen again. */
export const putUnder = (at: Contract, by: Speaking, law: FundLaw | null): IntentPlan => ({ asks: [asked(at, { kind: 'under', under: law }, wordOf(by))] })
/** Bring `brings` of one asset for at least `least` of the other. `note`: a number that the strategy may go by. `units`: what it may take of the entry's fuel. `testers`: runtime checker modules declared when the strategy runs under C5 `tested` laws. */
export function dealWithFund(at: Contract, terms: FundTerms, program: Uint8Array, by: Party, side: 0 | 1, brings: bigint, least: bigint, { note = 0n, units = 400, testers = [] as readonly Uint8Array[] } = {}): IntentPlan {
  const payee = accountOf(by)
  return { asks: [asked(at, { kind: 'deal', note, side, least, payee, units, brings, program }, { from: mine(at, terms), pays: terms.of.map(of => ({ of, to: payee })), content: [program, ...testers] })],
    gives: brings ? [{ from: { owner: by, resourceId: terms.of[side]! }, amount: brings, to: at.at }] : [], wants: least ? [{ by, of: terms.of[1 - side]!, amount: least }] : [] }
}
export const withdrawFromFund = (at: Contract, terms: FundTerms, by: Speaking, side: 0 | 1, amount: bigint, payee: Uint8Array): IntentPlan =>
  ({ asks: [asked(at, { kind: 'withdraw', side, payee, amount }, { ...wordOf(by), from: [mine(at, terms)[side]!], pays: [{ of: terms.of[side]!, to: payee }] })] })

/** What a checker's run came to: which program and proof it was about, and the marks that nobody knows who hasn't run it. */
export interface Checked { readonly module: Uint8Array; readonly proof: Uint8Array; readonly marks: Uint8Array }
const Keeps = record({ law: id, marks: id, proof: id, program: id }), Breaks = record({ law: id, program: id })
/** The word of checkers who ran the check themselves. They sign one statement, so all of them had the same marks. */
export const keepsLaw = (ledger: LedgerId, law: Uint8Array, { module, proof, marks }: Checked, checkers: readonly Signer[]): SignedStatement =>
  signStatement(ledger, statementType('chronolog-ledger/example/keeps-law/v1'), Keeps, { law, marks, proof, program: module }, checkers)
/** Stop a strategy that breaks the law after all, for good. Anybody may enter it. */
export const stopStrategy = (at: Contract, ledger: LedgerId, law: Uint8Array, program: Uint8Array, checkers: readonly Signer[], by: Uint8Array): IntentPlan =>
  ({ asks: [asked(at, { kind: 'stop', program })], signers: [by], statements: [signStatement(ledger, statementType('chronolog-ledger/example/breaks-law/v1'), Breaks, { law, program }, checkers)] })
