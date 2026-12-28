import { equalBytes, toHex } from '@chronolog-ledger/core'
import { personOf } from './account.js'
import { newOnce } from './accounts.js'
import { bookAsked, draw, entryPayload, idOf, signDrawn, toSign, unsigned, type AskBelow, type Drawn, type IntentPlan, type LedgerTerms, type Needs, type Principal, type Signable, type SignedEntry, type Signer } from './intent.js'
import { reviewIntent, type IntentReview } from './review.js'

/** What a wallet needs of a ledger; a `LedgerSession` has it. */
export interface WalletLedger<Result> {
  /** Which ledger it is, and what it allows, as its program says itself. */
  terms(): Promise<LedgerTerms>
  /** The program of accounts about which several decide, as this ledger's apps use it. Null: none. */
  readonly accountProgram: Uint8Array | null
  /** The program of accounts for something set aside, as this ledger's apps use it. Null: none. */
  readonly termsProgram: Uint8Array | null
  /** What a program needs that is asked this, as it says itself. */
  needs(below: AskBelow): Promise<Needs>
  /** The most an entry can count, which its bytes tell. One that counts more than the ledger allows nobody is asked to sign. */
  bound(payload: Uint8Array): Promise<bigint>
  /**
   * `keys`: of those who sign what the entry holds. The log keeps the ones it has not seen beside the entry, or under its seal in a private ledger.
   * `approved`: the transaction (its id) that this device's person agreed to, since to enter it can be to sign it.
   */
  submit(entry: SignedEntry, options: { commandId: string; keys: readonly Uint8Array[]; approved: Uint8Array }): Promise<Result>
}
/** Shows a person what they are about to sign and answers with their decision. */
export type Approve = (review: IntentReview, what: Signable) => boolean | Promise<boolean>

/**
 * One person's key on one ledger. Nothing is signed that `approve` has not seen: it gets the review
 * of the very deal the key then signs (`reviewIntent`), made from the deal itself,
 * not from what the caller says it does. An app's page has no signing prompt of its own; this is it.
 */
export class Wallet<Result> {
  constructor(readonly ledger: WalletLedger<Result>, private readonly signer: Signer, private readonly approve: Approve,
    /** Other principals that are this person beside their key and their own account (`personOf`), such as an account that their devices share. */
    private readonly accounts: readonly Uint8Array[] = []) {}

  get principalId(): Uint8Array { return this.signer.principalId }

  review(what: Signable): IntentReview {
    const is = (known: Uint8Array | null) => (program: Uint8Array) => !!known && equalBytes(program, known)
    const own = this.ledger.accountProgram ? [personOf(this.ledger.accountProgram, this.principalId).at] : []
    return reviewIntent(what, [this.principalId, ...own, ...this.accounts], { isAccount: is(this.ledger.accountProgram), isTerms: is(this.ledger.termsProgram) })
  }

  private async agree(what: Signable): Promise<boolean> { return await this.approve(this.review(what), what) }

  /** This person's signature on a deal, such as one that others drew up and sign too; null when they decline. */
  async sign({ deal, own }: Signable): Promise<Uint8Array | null> {
    // What is reviewed is what is signed, whatever the caller does with its object meanwhile
    const what = structuredClone({ deal, own })
    return await this.agree(what) ? this.signer.sign(toSign(what)) : null
  }

  /**
   * Review, sign and submit a plan, or what was drawn up from one; null when the person declines. A plan that others sign as well
   * needs their signatures: `cosigners` answers with each one's, or null.
   * What it carries out happens once, however often it is sent: with the `once` of the plan, or else a new one (`newOnce`).
   */
  async send(wanted: IntentPlan | Drawn, options: { readonly cosigners?: readonly Cosigner[]; readonly others?: readonly Principal[] } = {}): Promise<Result | null> {
    const terms = await this.ledger.terms()
    // Nothing but what was reviewed goes into the entry, since no signature of its own would tell the difference
    const needs = (below: AskBelow) => this.ledger.needs(below)
    const drawn = structuredClone('deal' in wanted ? wanted : await draw(terms, { ...wanted, once: { id: newOnce(), ...wanted.once } }, needs, this.signer.principalId)), { deal, own } = drawn
    const book = bookAsked(terms, drawn), work = await this.ledger.bound(entryPayload(terms, unsigned(terms, drawn), book, await needs(book))), { maxFuel } = terms
    if (work > maxFuel) throw new RangeError(`LEDGER_WORK_TOO_LARGE:${work}>${maxFuel}`)
    if (!await this.agree({ deal, own })) return null
    const signed: Signer[] = [this.signer]
    for (const c of options.cosigners ?? []) {
      const signature = await c.sign(structuredClone({ deal, own }))
      if (!signature) return null
      signed.push({ principalId: c.principalId, publicKey: c.publicKey, sign: () => signature })
    }
    return await this.ledger.submit(signDrawn(terms, drawn, signed), { commandId: toHex(deal.once.id), keys: [...signed, ...options.others ?? []].map(p => p.publicKey), approved: idOf(drawn) })
  }
}
/** Someone else who signs the same deal, wherever their key is. */
export interface Cosigner extends Principal { sign(what: Signable): Promise<Uint8Array | null> }
