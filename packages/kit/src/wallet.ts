import { sigPayload, toHex, txId, type IntentBody, type LedgerImport, type ObjectRef, type SignedStatement, type TransitionIntent, type VersionedObject } from '@chronolog-ledger/core'
import { newCommandId, withCommandId } from './accounts.js'
import { buildIntent, requireWork, signTransition, type IntentPlan, type LedgerTerms, type Principal, type Signer } from './intent.js'
import { reviewIntent, type IntentReview } from './review.js'

/** What a wallet needs of a ledger; a `LedgerSession` has it. */
export interface WalletLedger<Result> {
  readonly ref: LedgerTerms
  /** A live object by id (hex), as this device has folded it. */
  object(id: string): Promise<VersionedObject | null>
  submit(transition: { intent: TransitionIntent; keys: readonly Uint8Array[]; statements: readonly SignedStatement[]; imports: readonly LedgerImport[]; evidence: readonly Uint8Array[] },
    options: { commandId: string }): Promise<Result>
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
    const held = new Map(await Promise.all([...body.consumedInputs, ...body.readOnlyRefs.flatMap(r => r.kind === 'object' ? [r.objectRef] : [])].map(async r => [toHex(r.objectId), await this.ledger.object(toHex(r.objectId))] as const)))
    return reviewIntent(body, [this.principalId, ...this.accounts], (r: ObjectRef) => held.get(toHex(r.objectId)))
  }

  /** This person's signature on an intent, such as one that others drew up and sign too; null when they decline. */
  async sign(body: IntentBody): Promise<Uint8Array | null> {
    // What is reviewed is what is signed, whatever the caller does with its object meanwhile
    const own = structuredClone(body)
    return await this.approve(await this.review(own), own) ? this.signer.sign(sigPayload(own.logId, own.domainId, txId(own))) : null
  }

  /**
   * Review, sign and submit a plan; null when the person declines. A plan that others sign as well
   * needs their signatures: `cosigners` answers with each one's, or null.
   * With the same `commandId` the request may be sent again and happens once (`withCommandId`).
   */
  async send(wanted: IntentPlan, options: { readonly commandId?: string; readonly cosigners?: readonly Cosigner[]; readonly others?: readonly Principal[] } = {}): Promise<Result | null> {
    const commandId = options.commandId ?? toHex(newCommandId()), plan = withCommandId(wanted, commandId)
    const body = buildIntent(this.ledger.ref, plan)
    requireWork(this.ledger.ref, plan, body)
    const mine = await this.sign(body)
    if (!mine) return null
    const signed: Signer[] = [{ ...this.signer, sign: () => mine }]
    for (const c of options.cosigners ?? []) {
      const signature = await c.sign(body)
      if (!signature) return null
      signed.push({ principalId: c.principalId, publicKey: c.publicKey, sign: () => signature })
    }
    return await this.ledger.submit(signTransition(this.ledger.ref, plan, signed, options.others), { commandId })
  }
}
/** Someone else who signs the same intent, wherever their key is. */
export interface Cosigner extends Principal { sign(body: IntentBody): Promise<Uint8Array | null> }
