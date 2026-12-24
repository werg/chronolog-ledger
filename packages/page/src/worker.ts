import type { LogApplicationSession } from '@chronolog/peer-session/log-service'
import { assetId, equalBytes, IntentBody, LaidRow, principalId, toHex, txId, unitAsset, type GenesisForm } from '@chronolog-ledger/core'
import { keySigner, Wallet, type Cosigner, type Drawn, type IntentReview, type LedgerTerms, type Principal } from '@chronolog-ledger/kit'
import { LedgerSession, type Asset, type Dispute, type LedgerOptions, type RowFilter, type SubmitResult, type ThingFilter } from '@chronolog-ledger/runtime/page'

import { rowPath, type AssetNamed, type TransactionAsked } from './asked.js'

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
  /** The page's owner makes the ledger, once: its rules (`ledger.wasm` of `buildPageFiles`, or a program of their own), what there is from the start, and the contracts, such as `account.wasm`. */
  setUp(program: Uint8Array, genesis?: GenesisForm): Promise<LedgerStatus>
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
  /** Sign a proposal and submit it. One that others sign too needs their signatures. */
  approve(id: string, others?: readonly Signature[]): Promise<SubmitResult>
  /** Review an intent someone else drew up, to sign it for them. */
  consider(body: IntentBody, accounts?: readonly Uint8Array[]): Promise<Proposal>
  /** Sign a proposal without submitting it. */
  sign(id: string): Promise<Signature>
  /**
   * What the approval window has to see of a proposal so that the person's own key signs it there (`LedgerClient.approveIn`). `who`: that key, by its principal. `more`: what the
   * ledger doesn't know, which units of a collection it is about and what the page calls things and people.
   */
  asking(id: string, who: Uint8Array, more?: AskingMore): Promise<TransactionAsked>
  decline(id: string): Promise<void>
  /** Whether a written transition still stands and is final. */
  fact(factId: string): Promise<{ readonly status: string; readonly outcome: string | null }>
  /** What was shown as final here and is not, because the ledger's committee certified two histories; null when it did not. */
  dispute(): Promise<Dispute | null>
}
export interface AskingMore {
  readonly units?: readonly { readonly collection: Uint8Array; readonly unit: Uint8Array }[]
  /** By id (hex), of an asset or a person. */
  readonly names?: Readonly<Record<string, string>>
}
export const PREFIX = 'ledger.'
/** What each call needs of the tab: the owner's Worker may serve tabs that only read. */
const ACCESS = { status: 'read', assets: 'read', balances: 'read', things: 'read', state: 'read', rows: 'read', row: 'read', fact: 'read', dispute: 'read',
  propose: 'write', approve: 'write', consider: 'write', sign: 'write', asking: 'write', decline: 'write', setUp: 'admin' } as const satisfies Record<keyof LedgerCalls, string>
/** Proposals nobody answered; the oldest go first. */
const WAITING = 32

const refused = (code: string, message: string) => Object.assign(new Error(message), { code })

/** The ledger as methods a page's Worker serves: `export default ledgerExtension()` is a whole `worker-extensions.mjs`. */
export function ledgerExtension(options: LedgerOptions = {}) {
  return async ({ app, identity }: WorkerContext) => {
    const ledger = LedgerSession.on(app, options), signer = keySigner(identity)
    const waiting = new Map<string, { readonly body: IntentBody; readonly drawn: Drawn | null }>()
    const me: Principal = { principalId: signer.principalId, publicKey: signer.publicKey }
    // The key signs only the intent that was reviewed
    const wallet = (id: string, accounts?: readonly Uint8Array[]) => new Wallet(ledger, signer, (_, body) => toHex(txId(body)) === id, accounts)
    const wait = async (body: IntentBody, drawn: Drawn | null, accounts?: readonly Uint8Array[]): Promise<Proposal> => {
      const id = toHex(txId(body)), review = await wallet(id, accounts).review(body)
      waiting.set(id, { body, drawn })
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
        const refusal = await ledger.refusal()
        return { refusal, ref: refusal === null ? await ledger.terms() : null, me, accountProgram: ledger.accountProgram, stopped: ledger.stopped }
      },
      async setUp(program, genesis = {}) {
        if (ledger.binding) throw refused('LEDGER_EXISTS', 'This page has a ledger already')
        await ledger.bind(program, genesis)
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
        const { drawn, body } = take(id)
        if (!drawn) throw refused('LEDGER_PROPOSAL_FOREIGN', 'Whoever drew this intent up submits it')
        const cosigners: Cosigner[] = others.map(o => ({ principalId: principalId(o.publicKey), publicKey: o.publicKey, sign: async () => o.signature }))
        try {
          // It says what it carries out once: approving it again after a failure is the same request
          return (await wallet(id).send(drawn, { cosigners }))!
        } catch (error) {
          waiting.set(id, { drawn, body })
          throw error
        }
      },
      async sign(id) {
        const { body } = take(id)
        if (!body.signers.some(x => equalBytes(x, me.principalId))) throw refused('LEDGER_NOT_A_SIGNER', 'This intent does not need your signature')
        return { publicKey: me.publicKey, signature: (await wallet(id).sign(body))! }
      },
      async asking(id, who, { units = [], names = {} } = {}) {
        const waits = waiting.get(id)
        if (!waits) throw refused('LEDGER_PROPOSAL_UNKNOWN', 'This proposal was answered already or is too old')
        const { body } = waits, laid = await Promise.all(body.rows.flatMap(r => r.kind === 'row' ? [toHex(r.rowId)] : []).map(async row => [row, await ledger.row(row)] as const))
        const rows = laid.length === 0 ? null : await app.show(ledger.domain, laid.map(([row]) => ({ path: rowPath(row), taker: null })))
        if (laid.length > 0 && rows === null) throw refused('LEDGER_ROWS_UNSIGNED', 'The ledger\'s signers have not said yet that these rows are there. Try again in a moment')
        // Whatever of the ledger's assets is named anywhere in it, by its id
        const bytes = IntentBody.encode(body), said = [bytes, ...laid.flatMap(([, row]) => row ? [LaidRow.encode(row)] : [])].map(toHex), named = (asset: Uint8Array) => said.some(s => s.includes(toHex(asset)))
        const known = new Map([...(await ledger.assets()).map(a => a.definition), ...body.definitions].map(d => [toHex(assetId(d)), d])), assets: AssetNamed[] = []
        for (const [asset, definition] of known) if (said.some(s => s.includes(asset)) || body.definitions.includes(definition)) assets.push({ definition, ...names[asset] !== undefined && { name: names[asset] } })
        for (const { collection, unit } of units) {
          const definition = known.get(toHex(collection)), asset = unitAsset(collection, unit), name = names[toHex(asset)]
          if (definition && (named(asset) || named(unit))) assets.push({ definition, unit, ...name !== undefined && { name } })
        }
        return { creator: ledger.genesis.creator, who, body: bytes, assets, rows, names }
      },
      async decline(id) { waiting.delete(id) },
      async fact(factId) { return { status: ledger.status(factId), outcome: ledger.outcome(factId) ?? null } },
      async dispute() { return ledger.dispute() },
    }
    const named = <T>(of: Readonly<Record<string, T>>) => Object.fromEntries(Object.entries(of).map(([name, x]) => [PREFIX + name, x]))
    return { methods: named({ ...calls }), access: named<string>(ACCESS), close: () => waiting.clear() }
  }
}
