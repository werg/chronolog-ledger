import { codec, utf8, type Of } from '@chronolog-ledger/core'
import { accountOf, type Asking, type IntentPlan, type Party, type Speaking, type Thing } from '@chronolog-ledger/kit'

/**
 * A fund's money, for which somebody's strategy trades (`crates/examples/fund`). The strategy is a program that is proved to keep the fund's law, joined with the
 * fund's own part (`docs/RATTLE.md`). It says what whoever brings something gets, and the law bounds that; whom the fund pays and who may take money out is the fund's.
 */
const { choice, id, list, nullable, record, u32, u64 } = codec
/** `of`: what the law calls ku, and corn. `owner`: who may take money out and change the strategy, a person or an account about which several decide. */
export const FundTerms = record({ of: list(id), owner: id })
export type FundTerms = Of<typeof FundTerms>
export const FundWish = choice({ begin: { terms: FundTerms }, deal: { payee: id, side: u32, least: u64, brings: u64, note: u64 }, withdraw: { payee: id, side: u32, amount: u64 }, change: { program: id, laws: nullable(id) } })
export const FUND_KEY = utf8('fund')
const asked = (at: Thing | { readonly thing: null; readonly program: Uint8Array }, wish: Of<typeof FundWish>, more: Partial<Asking> = {}): Asking => ({ ...at, input: FundWish.encode(wish), reads: [FUND_KEY], ...more })

/** `laws`: with it only a program that enough checkers have admitted under that law can ever trade for the fund. */
export const newFund = (program: Uint8Array, laws: Uint8Array | null, terms: FundTerms, by: Uint8Array): IntentPlan =>
  ({ asks: [asked({ thing: null, program }, { kind: 'begin', terms }, { laws })], signers: [by] })
/** Bring `brings` of one asset for at least `least` of the other. `note`: a number that the strategy may go by. */
export function dealWithFund(at: Thing, laws: Uint8Array | null, terms: FundTerms, by: Party, side: 0 | 1, brings: bigint, least: bigint, note = 0n): IntentPlan {
  const who = accountOf(by)
  return { asks: [asked(at, { kind: 'deal', payee: who, side, least, brings, note }, { laws, rows: terms.of.map(resourceId => ({ owner: at.thing, resourceId })), pays: terms.of.map(of => ({ of, to: who })) })],
    takes: brings ? [{ from: { owner: who, resourceId: terms.of[side]! }, amount: brings, to: at.thing, by }] : [], wants: least ? [{ by, of: terms.of[1 - side]!, amount: least }] : [] }
}
export function withdrawFromFund(at: Thing, laws: Uint8Array | null, terms: FundTerms, by: Speaking, side: 0 | 1, amount: bigint, payee: Uint8Array): IntentPlan {
  const of = terms.of[side]!
  return { asks: [asked(at, { kind: 'withdraw', payee, side, amount }, { laws, rows: [{ owner: at.thing, resourceId: of }], pays: [{ of, to: payee }], signers: by.signers ?? [], after: by.accounts ?? [] })] }
}
/** Another strategy from now on, whose module (`bytes`) the entry brings. `next`: other laws, which it has to be let in under (Spec 17 §8). Then it may also be the strategy that is there. */
export const changeStrategy = (at: Thing, laws: Uint8Array | null, by: Speaking, program: { readonly id: Uint8Array; readonly bytes: Uint8Array }, next: Uint8Array | null = null): IntentPlan =>
  ({ asks: [asked(at, { kind: 'change', program: program.id, laws: next }, { laws, nextLaws: next, signers: by.signers ?? [], after: by.accounts ?? [] })], programs: [program.bytes] })
