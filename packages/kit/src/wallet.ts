import { sigPayload, toHex, txId, type HeldRef, type IntentBody, type LedgerImport, type LaidRow, type ObjectRef, type SignedStatement, type TransitionIntent, type VersionedObject } from '@chronolog-ledger/core'
import { newOnce } from './accounts.js'
import { buildIntent, signTransition, unsignedPayload, type IntentPlan, type LedgerTerms, type Principal, type Signer } from './intent.js'
import { reviewIntent, type IntentReview } from './review.js'

/** What a wallet needs of a ledger; a `LedgerSession` has it. */
export interface WalletLedger<Result> {
  /** Which ledger it is, and what it allows, as its program says itself. */
  terms(): Promise<LedgerTerms>
  /** A live object, as this device has folded it. Its holder tells in which topic it is. */
  object(ref: HeldRef): Promise<VersionedObject | null>
  /** A row that was laid, by id (hex), as long as something is left in it. */
  row(id: string): Promise<LaidRow | null>
  /** The most a fact with this payload can count, which its bytes tell. One that counts more than the ledger allows nobody is asked to sign. */
  bound(payload: Uint8Array): Promise<bigint>
  /** `approved`: the transaction (its id) that this device's person agreed to, since to enter it can be to sign it. */
  submit(transition: { intent: TransitionIntent; keys: readonly Uint8Array[]; statements: readonly SignedStatement[]; imports: readonly LedgerImport[]; evidence: readonly Uint8Array[] },
    options: { commandId: string; approved: Uint8Array }): Promise<Result>
}
/** Shows a person what they are about to sign and answers with their decision. */
export type Approve = (review: IntentReview, body: IntentBody) => boolean | Promise<boolean>

/**
 * One person's key on one ledger. Nothing is signed that `approve` has not seen: it gets the review
 * of the very intent the key then signs (`reviewIntent`), made from the objects this device holds,
 * not from what the caller says they are. An app's page has no signing prompt of its own; this is it.
 */
export class Wallet<Result> {
  constructor(readonly ledger: WalletLedger<Result>, private readonly signer: Signer, private readonly approve: Approve,
    /** Other principals that are this person, such as the account their devices share. */
    private readonly accounts: readonly Uint8Array[] = []) {}

  get principalId(): Uint8Array { return this.signer.principalId }

  async review(body: IntentBody): Promise<IntentReview> {
    const held = new Map(await Promise.all([...body.consumedInputs.map(x => x.object), ...body.readOnlyRefs.flatMap(r => r.kind === 'object' ? [r.objectRef] : [])].map(async r => [toHex(r.objectId), await this.ledger.object(r)] as const)))
    const lying = new Map(await Promise.all(body.rows.flatMap(r => r.kind === 'row' ? [toHex(r.rowId)] : []).map(async id => [id, await this.ledger.row(id)] as const)))
    return reviewIntent(body, [this.principalId, ...this.accounts], { object: (r: ObjectRef) => held.get(toHex(r.objectId)), row: id => lying.get(toHex(id)) })
  }

  private async agree(body: IntentBody): Promise<boolean> { return await this.approve(await this.review(body), body) }

  /** This person's signature on an intent, such as one that others drew up and sign too; null when they decline. */
  async sign(body: IntentBody): Promise<Uint8Array | null> {
    // What is reviewed is what is signed, whatever the caller does with its object meanwhile
    const own = structuredClone(body)
    return await this.agree(own) ? this.signer.sign(sigPayload(own.logId, own.domainId, txId(own))) : null
  }

  /**
   * Review, sign and submit a plan; null when the person declines. A plan that others sign as well
   * needs their signatures: `cosigners` answers with each one's, or null. Where this person enters it
   * themselves (`LedgerTerms.author`), their signature on the entry is the one on what it holds.
   * What it carries out happens once, however often it is sent: with the `once` of the plan, or else a new one (`newOnce`).
   */
  async send(wanted: IntentPlan, options: { readonly cosigners?: readonly Cosigner[]; readonly others?: readonly Principal[] } = {}): Promise<Result | null> {
    const terms = await this.ledger.terms(), plan = { ...wanted, once: { id: newOnce(), ...wanted.once } }
    // Nothing but what was reviewed goes into the entry, since no signature of its own would tell the difference
    const body = structuredClone(buildIntent(terms, plan))
    const work = await this.ledger.bound(unsignedPayload(terms, plan, body)), { maxFuel } = terms
    if (work > maxFuel) throw new RangeError(`LEDGER_WORK_TOO_LARGE:${work}>${maxFuel}`)
    if (!await this.agree(body)) return null
    const signed: Signer[] = [this.signer]
    for (const c of options.cosigners ?? []) {
      const signature = await c.sign(structuredClone(body))
      if (!signature) return null
      signed.push({ principalId: c.principalId, publicKey: c.publicKey, sign: () => signature })
    }
    return await this.ledger.submit(signTransition(terms, plan, signed, options.others, body), { commandId: toHex(body.once.id), approved: txId(body) })
  }
}
/** Someone else who signs the same intent, wherever their key is. */
export interface Cosigner extends Principal { sign(body: IntentBody): Promise<Uint8Array | null> }
