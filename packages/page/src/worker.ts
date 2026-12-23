import type { LogApplicationSession } from '@chronolog/peer-session/log-service'
import { equalBytes, fromHex, principalId, toHex, txId, type IntentBody, type ResourceDescriptor, type VersionedObject } from '@chronolog-ledger/core'
import { buildIntent, escrow, hold, keySigner, motion, offer, order, office, person, treasury, vesting, Wallet, withCommandId, type Cosigner, type IntentPlan, type IntentReview, type LedgerRef, type Principal } from '@chronolog-ledger/kit'
import type { LedgerGenesis } from '@chronolog-ledger/ledger-program'
import { LedgerSession, type Allowance, type Asset, type Dispute, type LedgerContent, type ObjectFilter, type SubmitResult } from '@chronolog-ledger/runtime/page'

/** Every contract of the kit that needs no terms of its own; what a page's ledger runs when its owner names nothing else. */
export const KIT_PROGRAMS = [escrow, hold, vesting, treasury, office, person, motion, offer, order] as const

/** What the page's Worker hands an extension (Tendriller's `worker-extensions.mjs`): the session it owns and the device's key. */
export interface WorkerContext {
  readonly app: LogApplicationSession
  readonly identity: Parameters<typeof keySigner>[0]
}
/** The ledger on this device. `refusal` says why there is none to use; its owner sets it up when that is `INTERPRETER_UNREGISTERED`. */
export interface LedgerStatus {
  readonly refusal: string | null
  readonly ref: LedgerRef | null
  /** This device's own principal, which its key signs for. */
  readonly me: Principal
}
/** An intent waiting for its person. `id` is its transition id (hex), so a proposal names exactly what will be signed. */
export interface Proposal { readonly id: string; readonly body: IntentBody; readonly review: IntentReview }
/** Someone else's signature on the same intent, from their own `sign`. */
export interface Signature { readonly publicKey: Uint8Array; readonly signature: Uint8Array }

/**
 * The calls the Worker answers, by name. Values cross by structured clone, so amounts are bigints
 * and ids bytes as everywhere else. The page never holds the key: `propose` answers with the review
 * of the intent, and only `approve` with that proposal's id signs that same intent, once.
 */
export interface LedgerCalls {
  status(): Promise<LedgerStatus>
  /** The page's owner makes the ledger, once: its first resources, objects and accounts, and the contracts it will ever run. */
  setUp(genesis?: Omit<LedgerGenesis, 'logId' | 'domainId'>): Promise<LedgerStatus>
  assets(): Promise<Asset[]>
  /** What a principal's accounts hold, by resource id (hex). */
  balances(who: Uint8Array): Promise<Map<string, bigint>>
  /** The live objects, or those someone's key owns, a contract holds, or that are capabilities over someone's belongings. */
  objects(filter?: ObjectFilter): Promise<VersionedObject[]>
  /** Who may spend from an account or act for its owner, and what is left of each allowance. */
  allowances(grantor: Uint8Array): Promise<Allowance[]>
  object(id: string): Promise<VersionedObject | null>
  /** Draw up a plan as an intent and review it. `accounts` are other principals that are this person, such as the account their devices share. */
  propose(plan: IntentPlan, accounts?: readonly Uint8Array[]): Promise<Proposal>
  /** Sign a proposal and submit it. One that others sign too needs their signatures. */
  approve(id: string, others?: readonly Signature[]): Promise<SubmitResult>
  /** Review an intent someone else drew up, to sign it for them. */
  consider(body: IntentBody, accounts?: readonly Uint8Array[]): Promise<Proposal>
  /** Sign a proposal without submitting it. */
  sign(id: string): Promise<Signature>
  decline(id: string): Promise<void>
  /** Whether a written transition still stands and is final. */
  fact(factId: string): Promise<{ readonly status: string; readonly outcome: string | null }>
  /** What was shown as final here and is not, because the ledger's committee certified two histories; null when it did not. */
  dispute(): Promise<Dispute | null>
}
export const PREFIX = 'ledger.'
/** What each call needs of the tab: the owner's Worker may serve tabs that only read. */
const ACCESS = { status: 'read', assets: 'read', balances: 'read', objects: 'read', allowances: 'read', object: 'read', fact: 'read', dispute: 'read',
  propose: 'write', approve: 'write', consider: 'write', sign: 'write', decline: 'write', setUp: 'admin' } as const satisfies Record<keyof LedgerCalls, string>
/** Proposals nobody answered; the oldest go first. */
const WAITING = 32

const refused = (code: string, message: string) => Object.assign(new Error(message), { code })

/** The ledger as methods a page's Worker serves: `export default ledgerExtension(content)` is a whole `worker-extensions.mjs`. */
export function ledgerExtension(content: LedgerContent, options: { readonly domain?: string } = {}) {
  return async ({ app, identity }: WorkerContext) => {
    const ledger = await LedgerSession.on(app, { content, ...options }), signer = keySigner(identity)
    const waiting = new Map<string, { readonly body: IntentBody; readonly plan: IntentPlan | null }>()
    const me: Principal = { principalId: signer.principalId, publicKey: signer.publicKey }
    // The key signs only the intent that was reviewed, even if the ledger's config changed meanwhile
    const wallet = (id: string, accounts?: readonly Uint8Array[]) => new Wallet(ledger, signer, (_, body) => toHex(txId(body)) === id, accounts)
    const wait = async (body: IntentBody, plan: IntentPlan | null, accounts?: readonly Uint8Array[]): Promise<Proposal> => {
      const id = toHex(txId(body)), review = await wallet(id, accounts).review(body)
      waiting.set(id, { body, plan })
      for (const old of [...waiting.keys()].slice(0, -WAITING)) waiting.delete(old)
      return { id, body, review }
    }
    const take = (id: string) => {
      const p = waiting.get(id)
      if (!p) throw refused('LEDGER_PROPOSAL_UNKNOWN', 'This proposal was answered already or is too old')
      waiting.delete(id)
      return p
    }
    const calls: LedgerCalls = {
      async status() {
        const refusal = ledger.registrationRefusal()
        return { refusal, ref: refusal === null ? ledger.ref : null, me }
      },
      async setUp(genesis = {}) {
        if (ledger.registrationRefusal() === null) throw refused('LEDGER_EXISTS', 'This page has a ledger already')
        await ledger.register()
        const { logId, domainId } = ledger.config()
        await ledger.bind({ programs: KIT_PROGRAMS, ...genesis, logId: fromHex(logId), domainId })
        return calls.status()
      },
      assets: () => ledger.assets(),
      balances: who => ledger.balances(toHex(who)),
      objects: filter => ledger.objects(filter),
      allowances: grantor => ledger.allowances(grantor),
      object: id => ledger.object(id),
      propose: async (wanted, accounts) => {
        const plan = withCommandId(wanted)
        return wait(buildIntent(ledger.ref, plan), plan, accounts)
      },
      consider: async (body, accounts) => wait(structuredClone(body), null, accounts),
      async approve(id, others = []) {
        const { plan, body } = take(id)
        if (!plan) throw refused('LEDGER_PROPOSAL_FOREIGN', 'Whoever drew this intent up submits it')
        const cosigners: Cosigner[] = others.map(o => ({ principalId: principalId(o.publicKey), publicKey: o.publicKey, sign: async () => o.signature }))
        try {
          // The transition's id is its command id: approving it again after a failure is the same request
          const result = await wallet(id).send(plan, { commandId: id, cosigners })
          if (!result) throw refused('LEDGER_PROPOSAL_CHANGED', 'The ledger changed since this was reviewed; propose it again')
          return result
        } catch (error) {
          if ((error as { code?: unknown }).code !== 'LEDGER_PROPOSAL_CHANGED') waiting.set(id, { plan, body })
          throw error
        }
      },
      async sign(id) {
        const { body } = take(id)
        if (!body.requiredSigners.some(x => equalBytes(x, me.principalId))) throw refused('LEDGER_NOT_A_SIGNER', 'This intent does not need your signature')
        return { publicKey: me.publicKey, signature: (await wallet(id).sign(body))! }
      },
      async decline(id) { waiting.delete(id) },
      async fact(factId) { return { status: ledger.status(factId), outcome: ledger.outcome(factId)?.outcome ?? null } },
      async dispute() { return ledger.dispute() },
    }
    const named = <T>(of: Readonly<Record<string, T>>) => Object.fromEntries(Object.entries(of).map(([name, x]) => [PREFIX + name, x]))
    return { methods: named({ ...calls }), access: named<string>(ACCESS), close: () => waiting.clear() }
  }
}
