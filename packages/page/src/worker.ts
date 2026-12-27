import { askingFor, type AskingMore } from './asking.js'
import type { LogApplicationSession } from '@chronolog/peer-session/log-service'
import { equalBytes, principalId, rulesHash, toHex, txId, type Cost, type GenesisForm, type IntentBody, type LaidRow, type LedgerConfig, type SignedFee } from '@chronolog-ledger/core'
import { keySigner, unsignedPayload, Wallet, type Cosigner, type Drawn, type IntentReview, type LedgerTerms, type Principal } from '@chronolog-ledger/kit'
import { LedgerSession, type Asset, type Dispute, type LedgerOptions, type RowFilter, type RulesStand, type SubmitResult, type ThingFilter } from '@chronolog-ledger/runtime/page'

import type { TransactionAsked } from './asked.js'

/** What the page's Worker hands an extension (Tendriller's `worker-extensions.mjs`): the session it owns and the device's key. */
export interface WorkerContext {
  readonly app: LogApplicationSession
  readonly identity: Parameters<typeof keySigner>[0]
}
/** The ledger on this device. */
export interface LedgerStatus {
  /** `LEDGER_UNBOUND` while there is none, which the page's owner sets up; `LEDGER_INTERFACE_UNKNOWN` for one with a program of its own that this code cannot speak with. Null: it can be used. */
  readonly refusal: 'LEDGER_UNBOUND' | 'LEDGER_INTERFACE_UNKNOWN' | null
  readonly ref: LedgerTerms | null
  /** The program of accounts that several decide about, as this page uses it (`newAccount`). */
  readonly accountProgram: Uint8Array | null
  /** This device's own principal, which its key signs for. */
  readonly me: Principal
  /** What this device stopped at (`LedgerSession.stopped`): what came after it isn't counted here yet. Null: nothing. */
  readonly stopped: LedgerSession['stopped']
}
/** An intent waiting for its person. `id` is its transition id (hex), so a proposal names exactly what will be signed. `cost`: what entering it costs this device's account at most, also where it is refused then; null: nothing. */
export interface Proposal { readonly id: string; readonly body: IntentBody; readonly review: IntentReview; readonly cost: Cost | null }
/** Someone else's signature on the same intent, from their own `sign`. */
export interface Signature { readonly publicKey: Uint8Array; readonly signature: Uint8Array }
/** What somebody gave for an intent in the approval window: their signature on it, where it needs one, and that they pay for entering it, where that costs something. */
export interface Approved { readonly publicKey: Uint8Array; readonly signature: Uint8Array | null; readonly fee?: SignedFee | null }

/**
 * The calls the Worker answers, by name. Values cross by structured clone, so amounts are bigints
 * and ids bytes as everywhere else. The page never holds the key: `propose` answers with the review
 * of the intent, and only `approve` with that proposal's id signs that same intent, once.
 */
export interface LedgerCalls {
  status(): Promise<LedgerStatus>
  /** The page's owner makes the ledger, once: its rules (`@chronolog/ledger/ledger.wasm`, or a program of their own), what there is from the start with the contracts, such as `account.wasm`, and what its config says, such as what work costs (`fees`). */
  setUp(program: Uint8Array, genesis?: GenesisForm, config?: Partial<LedgerConfig>): Promise<LedgerStatus>
  assets(): Promise<Asset[]>
  /** What a principal's accounts hold, by resource id (hex). */
  balances(who: Uint8Array): Promise<Map<string, bigint>>
  /** The things that match, by id (hex), each with its program (hex): accounts several decide about, pools, vaults. */
  things(filter?: ThingFilter): Promise<Map<string, string>>
  /** What stands in a thing's state, or under an empty key which program it has. */
  state(thing: Uint8Array, key: Uint8Array): Promise<Uint8Array | null>
  /** What people set aside, hold for somebody or offer, by id (hex): whose it is, whom it names, and of which asset. */
  rows(filter?: RowFilter): Promise<Map<string, LaidRow>>
  row(id: string): Promise<LaidRow | null>
  /** Review what the page drew up (`drawUp`, which `LedgerClient.propose` does). `accounts` are other principals that are this person, such as the account their devices share. */
  propose(drawn: Drawn, accounts?: readonly Uint8Array[]): Promise<Proposal>
  /** Sign a proposal and submit it, for no more than it said that it costs, or paid by one of the others who signed that they do. One that others sign too needs their signatures. */
  approve(id: string, others?: readonly Approved[]): Promise<SubmitResult>
  /** Review an intent someone else drew up, to sign it for them. */
  consider(body: IntentBody, accounts?: readonly Uint8Array[]): Promise<Proposal>
  /** Sign a proposal without submitting it. */
  sign(id: string): Promise<Signature>
  /**
   * What the approval window has to see of a proposal so that the person's own key signs it there and pays for it (`LedgerClient.approveIn`). `who`: that key, by its principal. `more`: what the
   * ledger doesn't know, which units of a collection it is about and what the page calls things and people.
   */
  asking(id: string, who: Uint8Array, more?: AskingMore): Promise<TransactionAsked>
  decline(id: string): Promise<void>
  /** Whether a written transition still stands and is final. */
  fact(factId: string): Promise<{ readonly status: string; readonly outcome: string | null; /** Whether what it did stays: say "paid" from then on. */ readonly lasts: boolean }>
  /** What was shown as final here and is not, because the ledger's committee certified two histories; null when it did not. */
  dispute(): Promise<Dispute | null>
  /** Who can change the rules here, how long everybody sees it before, and what is decided and waits. */
  rules(): Promise<RulesStand & { /** What the rules in force are known by: a plan that names it as its `rules` is good under these alone. */ readonly hash: Uint8Array }>
}
export type { AskingMore } from './asking.js'
export const PREFIX = 'ledger.'
/** What each call needs of the tab: the owner's Worker may serve tabs that only read. */
const ACCESS = { status: 'read', assets: 'read', balances: 'read', things: 'read', state: 'read', rows: 'read', row: 'read', fact: 'read', dispute: 'read', rules: 'read',
  propose: 'write', approve: 'write', consider: 'write', sign: 'write', asking: 'write', decline: 'write', setUp: 'admin' } as const satisfies Record<keyof LedgerCalls, string>
/** Proposals nobody answered; the oldest go first. */
const WAITING = 32

const refused = (code: string, message: string) => Object.assign(new Error(message), { code })

/** The ledger as methods a page's Worker serves: `export default ledgerExtension()` is a whole `worker-extensions.mjs`. */
export function ledgerExtension(options: LedgerOptions = {}) {
  return async ({ app, identity }: WorkerContext) => {
    const ledger = LedgerSession.on(app, options), signer = keySigner(identity)
    const waiting = new Map<string, { readonly body: IntentBody; readonly drawn: Drawn | null; readonly cost: Cost | null }>()
    const me: Principal = { principalId: signer.principalId, publicKey: signer.publicKey }
    // The key signs only the intent that was reviewed
    const wallet = (id: string, accounts?: readonly Uint8Array[], agreed = 0n) => new Wallet(ledger, signer, (_, body, cost) => {
      if (cost && cost.most > agreed) throw refused('LEDGER_COSTS_MORE', 'It costs more now than it said. Propose it again')
      return toHex(txId(body)) === id
    }, accounts)
    const wait = async (body: IntentBody, drawn: Drawn | null, accounts?: readonly Uint8Array[]): Promise<Proposal> => {
      const id = toHex(txId(body)), [review, cost] = await Promise.all([wallet(id, accounts).review(body), drawn && ledger.cost(unsignedPayload(await ledger.terms(), drawn))])
      waiting.set(id, { body, drawn, cost })
      for (const old of [...waiting.keys()].slice(0, -WAITING)) waiting.delete(old)
      return { id, body, review, cost }
    }
    const take = (id: string) => {
      const p = waiting.get(id)
      if (!p) throw refused('LEDGER_PROPOSAL_UNKNOWN', 'This proposal was answered already or is too old')
      waiting.delete(id)
      return p
    }
    const calls: LedgerCalls = {
      async status() {
        const refusal = await ledger.refusal()
        return { refusal, ref: refusal === null ? await ledger.terms() : null, me, accountProgram: ledger.accountProgram, stopped: ledger.stopped }
      },
      async setUp(program, genesis = {}, config = {}) {
        if (ledger.binding) throw refused('LEDGER_EXISTS', 'This page has a ledger already')
        await ledger.bind(program, genesis, config)
        return calls.status()
      },
      assets: () => ledger.assets(),
      balances: who => ledger.balances(who),
      things: filter => ledger.things(filter),
      state: (thing, key) => ledger.state(thing, key),
      rows: filter => ledger.rows(filter),
      row: id => ledger.row(id),
      propose: async (drawn, accounts) => { const own = structuredClone(drawn); return wait(own.body, own, accounts) },
      consider: async (body, accounts) => wait(structuredClone(body), null, accounts),
      async approve(id, others = []) {
        const { drawn, body, cost } = take(id)
        if (!drawn) throw refused('LEDGER_PROPOSAL_FOREIGN', 'Whoever drew this intent up submits it')
        const cosigners: Cosigner[] = others.flatMap(({ publicKey, signature }) => signature ? [{ principalId: principalId(publicKey), publicKey, sign: async () => signature }] : []), fee = others.find(o => o.fee)?.fee ?? null
        try {
          // It says what it carries out once: approving it again after a failure is the same request
          return (await wallet(id, [], cost?.most).send(drawn, { cosigners, fee }))!
        } catch (error) {
          waiting.set(id, { drawn, body, cost })
          throw error
        }
      },
      async sign(id) {
        const { body } = take(id)
        if (!body.signers.some(x => equalBytes(x, me.principalId))) throw refused('LEDGER_NOT_A_SIGNER', 'This intent does not need your signature')
        return { publicKey: me.publicKey, signature: (await wallet(id).sign(body))! }
      },
      async asking(id, who, more) {
        const waits = waiting.get(id)
        if (!waits) throw refused('LEDGER_PROPOSAL_UNKNOWN', 'This proposal was answered already or is too old')
        return await askingFor(app, ledger, waits.body, who, { ...more, cost: waits.drawn && await ledger.cost(unsignedPayload(await ledger.terms(), waits.drawn), who) })
      },
      async decline(id) { waiting.delete(id) },
      async fact(factId) { return { status: ledger.status(factId), outcome: ledger.outcome(factId) ?? null, lasts: ledger.lasts(factId) } },
      async dispute() { return ledger.dispute() },
      async rules() { return { ...ledger.rulesStand, hash: rulesHash(ledger.rules) } },
    }
    const named = <T>(of: Readonly<Record<string, T>>) => Object.fromEntries(Object.entries(of).map(([name, x]) => [PREFIX + name, x]))
    return { methods: named({ ...calls }), access: named<string>(ACCESS), close: () => waiting.clear() }
  }
}
