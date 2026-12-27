import { equalBytes, feePayload, sigPayload, toHex, txId, type Cost, type IntentBody, type LaidRow, type SignedFee, type SignedStatement, type TransitionIntent } from '@chronolog-ledger/core'
import { newOnce } from './accounts.js'
import { drawUp, signDrawn, unsignedPayload, type Drawn, type IntentPlan, type LedgerTerms, type Principal, type Signer } from './intent.js'
import { reviewIntent, type IntentReview } from './review.js'

/** What a wallet needs of a ledger; a `LedgerSession` has it. */
export interface WalletLedger<Result> {
  /** Which ledger it is, and what it allows, as its program says itself. */
  terms(): Promise<LedgerTerms>
  /** The program of accounts about which several decide, as this ledger's apps use it. Null: none. */
  readonly accountProgram: Uint8Array | null
  /** A row that was laid, by id (hex), as long as something is left in it. */
  row(id: string): Promise<LaidRow | null>
  /** The most a fact with this payload can count, which its bytes tell. One that counts more than the ledger allows nobody is asked to sign. */
  bound(payload: Uint8Array): Promise<bigint>
  /** What it costs `payer` at most that this device enters a payload that says nothing of who pays, by what is known now. Null: nothing. */
  cost(payload: Uint8Array, payer: Uint8Array): Promise<Cost | null>
  /**
   * `keys`: of those who sign what the entry holds. The log keeps the ones it has not seen beside the entry, or under its seal in a private ledger.
   * `approved`: the transaction (its id) that this device's person agreed to, since to enter it can be to sign it. `most`: what they agreed that this may cost.
   * `fee`: that they pay it, signed, where the entry has the signature of another key.
   */
  submit(transition: { intent: TransitionIntent; statements: readonly SignedStatement[]; evidence: readonly Uint8Array[] },
    options: { commandId: string; keys: readonly Uint8Array[]; approved: Uint8Array; most: bigint; fee: SignedFee | null }): Promise<Result>
}
/** That the person of `signer` pays what it costs that another key enters this. Null: nothing to sign, since it costs nothing or their own signature on the entry says so. */
export const signFee = (signer: Pick<Signer, 'sign'>, body: IntentBody, cost: Cost | null): SignedFee | null => cost === null || cost.number === null ? null
  : { by: cost.by, most: cost.most, number: cost.number, signature: signer.sign(feePayload(body.logId, body.domainId, txId(body), cost.most, cost.number)) }
/** Shows a person what they are about to sign and answers with their decision. `cost`: what it costs them at most to enter it, also where it is refused then; null: nothing. */
export type Approve = (review: IntentReview, body: IntentBody, cost: Cost | null) => boolean | Promise<boolean>

/**
 * One person's key on one ledger. Nothing is signed that `approve` has not seen: it gets the review
 * of the very intent the key then signs (`reviewIntent`), made from the rows this device holds,
 * not from what the caller says they are. An app's page has no signing prompt of its own; this is it.
 */
export class Wallet<Result> {
  constructor(readonly ledger: WalletLedger<Result>, private readonly signer: Signer, private readonly approve: Approve,
    /** Other principals that are this person, such as the account their devices share. */
    private readonly accounts: readonly Uint8Array[] = []) {}

  get principalId(): Uint8Array { return this.signer.principalId }

  async review(body: IntentBody): Promise<IntentReview> {
    const lying = new Map(await Promise.all(body.rows.flatMap(r => r.kind === 'row' ? [toHex(r.rowId)] : []).map(async id => [id, await this.ledger.row(id)] as const)))
    return reviewIntent(body, [this.principalId, ...this.accounts], { row: id => lying.get(toHex(id)), isAccount: program => !!this.ledger.accountProgram && equalBytes(program, this.ledger.accountProgram) })
  }

  private async agree(body: IntentBody, cost: Cost | null): Promise<boolean> { return await this.approve(await this.review(body), body, cost) }

  /** This person's signature on an intent, such as one that others drew up and sign too; null when they decline. It costs them nothing: whoever enters it pays. */
  async sign(body: IntentBody): Promise<Uint8Array | null> {
    // What is reviewed is what is signed, whatever the caller does with its object meanwhile
    const own = structuredClone(body)
    return await this.agree(own, null) ? this.signer.sign(sigPayload(own.logId, own.domainId, txId(own))) : null
  }

  /**
   * Review, sign and submit a plan, or what was drawn up from one; null when the person declines. A plan that others sign as well
   * needs their signatures: `cosigners` answers with each one's, or null. Where this person enters it
   * themselves (`LedgerTerms.author`), their signature on the entry is the one on what it holds.
   * What it carries out happens once, however often it is sent: with the `once` of the plan, or else a new one (`newOnce`).
   * This person pays what it costs, unless somebody else signed that they do (`fee`).
   */
  async send(wanted: IntentPlan | Drawn, options: { readonly cosigners?: readonly Cosigner[]; readonly others?: readonly Principal[]; readonly fee?: SignedFee | null } = {}): Promise<Result | null> {
    const terms = await this.ledger.terms()
    // Nothing but what was reviewed goes into the entry, since no signature of its own would tell the difference
    const drawn = structuredClone('body' in wanted ? wanted : drawUp(terms, { ...wanted, once: { id: newOnce(), ...wanted.once } }, this.signer.principalId)), { body } = drawn
    const payload = unsignedPayload(terms, drawn), work = await this.ledger.bound(payload), { maxFuel } = terms
    if (work > maxFuel) throw new RangeError(`LEDGER_WORK_TOO_LARGE:${work}>${maxFuel}`)
    const cost = options.fee ? null : await this.ledger.cost(payload, this.principalId)
    if (!await this.agree(body, cost)) return null
    const signed: Signer[] = [this.signer]
    for (const c of options.cosigners ?? []) {
      const signature = await c.sign(structuredClone(body))
      if (!signature) return null
      signed.push({ principalId: c.principalId, publicKey: c.publicKey, sign: () => signature })
    }
    return await this.ledger.submit(signDrawn(terms, drawn, signed), { commandId: toHex(body.once.id), keys: [...signed, ...options.others ?? []].map(p => p.publicKey), approved: txId(body),
      most: options.fee?.most ?? cost?.most ?? 0n, fee: options.fee ?? signFee(this.signer, body, cost) })
  }
}
/** Someone else who signs the same intent, wherever their key is. */
export interface Cosigner extends Principal { sign(body: IntentBody): Promise<Uint8Array | null> }
