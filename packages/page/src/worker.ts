import { askingFor, type AskingMore } from './asking.js'
import type { LogApplicationSession } from '@chronolog/peer-session/log-service'
import { contentRef, equalBytes, principalId, rulesHash, toHex, type GenesisForm } from '@chronolog-ledger/core'
import { idOf, keySigner, Wallet, type AskBelow, type Beside, type Cosigner, type Drawn, type IntentReview, type LedgerTerms, type Needs, type Principal, type Signable, type terms } from '@chronolog-ledger/kit'
import { LedgerSession, type Asset, type Dispute, type LawPolicy, type LedgerOptions, type LedgerPrograms, type RulesForm, type RulesStand, type ShownRecord, type SubmitResult, type ContractFilter } from '@chronolog-ledger/runtime/page'

import type { TransactionAsked } from './asked.js'

/** What the page's Worker hands an extension (Tendriller's `worker-extensions.mjs`): the session it owns and the device's key. */
export interface WorkerContext {
  readonly app: LogApplicationSession
  readonly identity: Parameters<typeof keySigner>[0]
  /** Where in the log the ledger is, if not at `ledger`. */
  readonly domain?: string
}
/** The ledger on this device. */
export interface LedgerStatus {
  /** `LEDGER_UNBOUND` while there is none, which the page's owner sets up; `LEDGER_INTERFACE_UNKNOWN` for one with a program of its own that this code cannot speak with. Null: it can be used. */
  readonly refusal: 'LEDGER_UNBOUND' | 'LEDGER_INTERFACE_UNKNOWN' | null
  readonly ref: LedgerTerms | null
  /** The program of accounts that several decide about, as this page uses it (`newAccount`). */
  readonly accountProgram: Uint8Array | null
  /** That of accounts for something set aside (`terms`). */
  readonly termsProgram: Uint8Array | null
  /** This device's own principal, which its key signs for. */
  readonly me: Principal
  /** What this device stopped at (`LedgerSession.stopped`): what came after it isn't counted here yet. Null: nothing. */
  readonly stopped: LedgerSession['stopped']
}
/** A deal waiting for its person. `id` is the name that is signed (hex), so a proposal names exactly what will be. */
export interface Proposal { readonly id: string; readonly what: Signable; readonly review: IntentReview }
/** A deal that someone else drew up. */
export type Considered = Signable & Beside
/** Someone else's signature on the same deal, from their own `sign`. */
export interface Signature { readonly publicKey: Uint8Array; readonly signature: Uint8Array }
/** What somebody gave for a deal in the approval window: their signature on it. */
export interface Approved { readonly publicKey: Uint8Array; readonly signature: Uint8Array }
/** Law policy, monotonic top-level constitution, and shown law records on this log (`LedgerCalls.laws`). */
export interface LedgerLaws {
  readonly policy: LawPolicy | null
  readonly constitution: readonly string[]
  readonly shown: readonly ShownRecord[]
}

/**
 * The calls the Worker answers, by name. Values cross by structured clone, so amounts are bigints
 * and ids bytes as everywhere else. The page never holds the key: `propose` answers with the review
 * of the deal, and only `approve` with that proposal's id signs that same deal, once.
 */
export interface LedgerCalls {
  status(): Promise<LedgerStatus>
  /** The page's owner makes the ledger, once: its rules and its money book (`@chronolog/ledger/rules.wasm` and `book.wasm`, or programs of their own) with the contracts it starts with, such as `account.wasm`, what there is from the start, and what its config says. */
  setUp(programs: LedgerPrograms, genesis?: GenesisForm, config?: RulesForm): Promise<LedgerStatus>
  assets(): Promise<Asset[]>
  /** What a principal's accounts hold, by resource id (hex). */
  balances(who: Uint8Array): Promise<Map<string, bigint>>
  /** The accounts with a program that match, by id (hex), each with its program (hex): accounts several decide about, pools, vaults. */
  contracts(filter?: ContractFilter): Promise<Map<string, string>>
  /** What stands in the state of an account's program, or under an empty key which program it has. */
  state(at: Uint8Array, key: Uint8Array): Promise<Uint8Array | null>
  /** What people set aside, hold for somebody or offer, that names `named`: as its owner, as one who may take it, or as where it goes. By default all of it. */
  lots(named?: Uint8Array): Promise<terms.Lot[]>
  /** What a contract needs that is asked this, as it says itself: `LedgerClient.propose` draws a plan up with it. */
  needs(below: AskBelow): Promise<Needs>
  /** Keep a contract's program here, for a plan that is the first to ask it. The log gets it with the entry. Its name is what plans ask it by. */
  bring(program: Uint8Array): Promise<Uint8Array>
  /** Review what the page drew up (`draw`, which `LedgerClient.propose` does). `accounts` are other principals that are this person, such as the account their devices share. */
  propose(drawn: Drawn, accounts?: readonly Uint8Array[]): Promise<Proposal>
  /** Sign a proposal and submit it. One that others sign too needs their signatures. */
  approve(id: string, others?: readonly Approved[]): Promise<SubmitResult>
  /** Review a deal someone else drew up, to sign it for them. `brings`, `statements`: what it has only the hash of, for the approval window to show. */
  consider(what: Considered, accounts?: readonly Uint8Array[]): Promise<Proposal>
  /** Sign a proposal without submitting it. */
  sign(id: string): Promise<Signature>
  /**
   * What the approval window has to see of a proposal so that the person's own key signs it there (`LedgerClient.approveIn`). `who`: that key, by its principal. `more`: what the
   * ledger doesn't know, which units of a collection it is about and what the page calls things and people.
   */
  asking(id: string, who: Uint8Array, more?: AskingMore): Promise<TransactionAsked>
  decline(id: string): Promise<void>
  /** Whether an entry still stands and is final. */
  fact(factId: string): Promise<{ readonly status: string; readonly outcome: string | null; /** Whether what it did stays: say "paid" from then on. */ readonly lasts: boolean }>
  /** What was shown as final here and is not, because the ledger's committee certified two histories; null when it did not. */
  dispute(): Promise<Dispute | null>
  /** Who can change the rules here, how long everybody sees it before, and what is decided and waits. */
  rules(): Promise<RulesStand & { /** What the rules in force are known by: a plan that names it as its `rules` is good under these alone. */ readonly hash: Uint8Array }>
  /** Law policy, top-level constitution, and shown law rows on this log. */
  laws(): Promise<LedgerLaws>
  /** Whether `program` is currently shown to keep `law`, accounting for convictions and transitive lemmas. */
  isLawShown(program: Uint8Array | string, law: Uint8Array | string): Promise<boolean>
}
export type { AskingMore } from './asking.js'
export const PREFIX = 'ledger.'
/** What each call needs of the tab: the owner's Worker may serve tabs that only read. */
const ACCESS = { status: 'read', assets: 'read', balances: 'read', contracts: 'read', state: 'read', lots: 'read', fact: 'read', dispute: 'read', rules: 'read', laws: 'read', isLawShown: 'read',
  needs: 'read', bring: 'write', propose: 'write', approve: 'write', consider: 'write', sign: 'write', asking: 'write', decline: 'write', setUp: 'admin' } as const satisfies Record<keyof LedgerCalls, string>
/** Proposals nobody answered; the oldest go first. */
const WAITING = 32

const refused = (code: string, message: string) => Object.assign(new Error(message), { code })

/** The ledger as methods a page's Worker serves: `export default ledgerExtension()` is a whole `worker-extensions.mjs`. */
export function ledgerExtension(options: LedgerOptions = {}) {
  return async ({ app, identity }: WorkerContext) => {
    const ledger = LedgerSession.on(app, options), signer = keySigner(identity)
    const waiting = new Map<string, { readonly what: Considered; readonly drawn: Drawn | null }>()
    const me: Principal = { principalId: signer.principalId, publicKey: signer.publicKey }
    // The key signs only the deal that was reviewed
    const wallet = (id: string, accounts?: readonly Uint8Array[]) => new Wallet(ledger, signer, (_, what) => toHex(idOf(what)) === id, accounts)
    const wait = async (what: Considered, drawn: Drawn | null, accounts?: readonly Uint8Array[]): Promise<Proposal> => {
      const id = toHex(idOf(what)), review = await wallet(id, accounts).review(what)
      waiting.set(id, { what, drawn })
      for (const old of [...waiting.keys()].slice(0, -WAITING)) waiting.delete(old)
      return { id, what, review }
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
        return { refusal, ref: refusal === null ? await ledger.terms() : null, me, accountProgram: ledger.accountProgram, termsProgram: ledger.termsProgram, stopped: ledger.stopped }
      },
      async setUp(programs, genesis = {}, config = {}) {
        if (ledger.binding) throw refused('LEDGER_EXISTS', 'This page has a ledger already')
        await ledger.bind(programs, genesis, config)
        return calls.status()
      },
      assets: () => ledger.assets(),
      balances: who => ledger.balances(who),
      contracts: filter => ledger.contracts(filter),
      state: (at, key) => ledger.state(at, key),
      lots: named => ledger.lots(named),
      needs: below => ledger.needs(below),
      async bring(program) { await ledger.putContent(program); return contentRef(program) },
      propose: async (drawn, accounts) => { const mine = structuredClone(drawn); return wait({ deal: mine.deal, own: mine.own, brings: mine.brings, statements: mine.statements }, mine, accounts) },
      consider: async ({ deal, own, brings = [], statements = [] }, accounts) => wait(structuredClone({ deal, own, brings, statements }), null, accounts),
      async approve(id, others = []) {
        const { drawn, what } = take(id)
        if (!drawn) throw refused('LEDGER_PROPOSAL_FOREIGN', 'Whoever drew this deal up submits it')
        const cosigners: Cosigner[] = others.map(({ publicKey, signature }) => ({ principalId: principalId(publicKey), publicKey, sign: async () => signature }))
        try {
          // It says what it carries out once: approving it again after a failure is the same request
          return (await wallet(id).send(drawn, { cosigners }))!
        } catch (error) {
          waiting.set(id, { drawn, what })
          throw error
        }
      },
      async sign(id) {
        const { what } = take(id)
        if (!what.deal.signers.some(x => equalBytes(x, me.principalId))) throw refused('LEDGER_NOT_A_SIGNER', 'This deal does not need your signature')
        return { publicKey: me.publicKey, signature: (await wallet(id).sign(what))! }
      },
      async asking(id, who, more) {
        const waits = waiting.get(id)
        if (!waits) throw refused('LEDGER_PROPOSAL_UNKNOWN', 'This proposal was answered already or is too old')
        return await askingFor(ledger, (domain, rows) => app.show(domain, rows), waits.what, who, more)
      },
      async decline(id) { waiting.delete(id) },
      async fact(factId) { return { status: ledger.status(factId), outcome: ledger.outcome(factId) ?? null, lasts: ledger.lasts(factId) } },
      async dispute() { return ledger.dispute() },
      async rules() { return { ...ledger.rulesStand, hash: rulesHash(ledger.rules) } },
      async laws() { return { policy: ledger.lawPolicy(), constitution: ledger.constitution(), shown: ledger.shownLaws() } },
      async isLawShown(program, law) { return ledger.isLawShown(program, law) },
    }
    const named = <T>(of: Readonly<Record<string, T>>) => Object.fromEntries(Object.entries(of).map(([name, x]) => [PREFIX + name, x]))
    return { methods: named({ ...calls }), access: named<string>(ACCESS), close: () => waiting.clear() }
  }
}
