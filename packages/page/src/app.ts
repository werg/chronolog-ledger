/**
 * A ledger for an app that is proved in Lean (`formal/pay`, packages/ui): what the app is told of somebody's money, and how a payment that it sends gets there. The bytes of a
 * payment are Lean's (`Pay.rules`). The key signs just these, which `ledger.submit` holds to the name of what is in the entry, and nothing else (`Pay.OnlyHanded`).
 */
import type { LogApplicationSession } from '@chronolog/peer-session/log-service'
import { equalBytes, IntentBody, prefixedHash, principalId, toHex, topic } from '@chronolog-ledger/core'
import { newOnce } from '@chronolog-ledger/kit'
import { LedgerSession } from '@chronolog-ledger/runtime/page'
import type { MakeWorld } from '@chronolog-ledger/ui/device'
import type { Signature, WorkerContext } from './worker.js'

/** What the ledger doesn't know: which asset the app is about, and what it calls people, by their principals. */
export interface About {
  readonly currency: { readonly name: string; readonly asset: Uint8Array }
  readonly people: readonly { readonly key: Uint8Array; readonly name: string }[]
}

/** Configuration for the flagship Account + Rows/Offers verified app (`formal/pay/Account.lean`). */
export interface AccountAbout extends About {
  readonly quoteCurrency: { readonly name: string; readonly asset: Uint8Array }
  /** Optional shared `account.wasm` thing id (defaults to the device principal). */
  readonly accountId?: Uint8Array
  /** Optional `account.wasm` program id (defaults to `ledger.accountProgram` or 32 zero bytes). */
  readonly accountProgram?: Uint8Array
  /** Scoped everyday spending limit enforced by the Guard Worker (`allowanceLimit`, in smallest units). */
  readonly allowanceLimit: bigint
  /**
   * Optional cross-origin Passkey Approval Window escalation hook (Spec 19 §4).
   * Called automatically for structural account asks (`body.asks.length > 0`) or commands exceeding the scoped right.
   */
  readonly escalate?: (body: IntentBody) => Promise<Signature | null>
}
/** `said`: what the app was told became of it, and undefined before that. `waits`: whoever still waits for the first answer. */
interface Sent { readonly once: Uint8Array; readonly name: Uint8Array; factId: string | null; said: string | null | undefined; waits: ((why: string | null) => void) | null }

const TX = 'chronolog-ledger/tx/v2', SENT = 64
const WORDS: Readonly<Record<string, string>> = { 'row:too_little': 'The account does not hold that much' }
const nat = (n: bigint) => (n <= BigInt(Number.MAX_SAFE_INTEGER) ? Number(n) : String(n))

/** For an app over `Pay.rules`: `export default provedApp(released(…), ofLedger(…))` is a whole `worker-extensions.mjs`. `about`: null as long as there is no money here. */
export const ofLedger = (about: (app: LogApplicationSession) => Promise<About | null>): MakeWorld<WorkerContext> => ({ app, identity }, later) => {
  const ledger = LedgerSession.on(app), me = principalId(identity.publicKey), sent = new Map<string, Sent>()

  /** Undefined while nobody can tell. */
  const became = async ({ once, name, factId }: Sent): Promise<string | null | undefined> => {
    if (factId === null) {
      // Whether it was carried out after all is the ledger's to say
      const [{ mark }] = await ledger.read({ kind: 'mark', mark: { kind: 'once', onceId: once }, topic: topic('account', me) })
      return mark && equalBytes(mark.txId, name) ? null : undefined
    }
    const code = ledger.outcome(factId)
    return code === undefined || code === 'pending' ? undefined : code === 'accepted' ? null : WORDS[code] ?? `The ledger says ${code}`
  }
  const check = async (id: string, it: Sent): Promise<void> => {
    const why = await became(it)
    if (why !== undefined && why !== it.said) {
      it.said = why
      if (it.waits) { it.waits(why); it.waits = null } else await later(id, why)
    }
    if (it.factId !== null && ledger.status(it.factId) === 'final') sent.delete(id)
  }
  const stop = app.onChange(() => { for (const [id, it] of sent) check(id, it).catch(() => {}) })

  return {
    async known() {
      const of = await ledger.refusal() === null ? await about(app) : null
      if (!of) return null
      const { asset, name } = of.currency, { logId, domainId } = await ledger.terms()
      const others = of.people.filter(p => !equalBytes(p.key, me)), keys = [me, ...others.map(p => p.key)], asked = keys.map(owner => ({ kind: 'balance' as const, owner, resourceId: asset }))
      const has = await ledger.read(...asked), final = await ledger.readFinal(...asked)
      const person = (i: number, called: string) => ({ key: toHex(keys[i]!), id: toHex(keys[i]!), name: called, source: ['directory'] as const, has: nat(has[i]!), final: nat(final.kind === 'final' ? final.answers[i]! : 0n) })
      // Who shares a name with somebody is told apart here. The promise lets nobody be paid whose name says less than who it is
      const calls = (p: { key: Uint8Array; name: string }) => (others.some(q => q !== p && q.name === p.name) ? `${p.name} (${toHex(p.key).slice(0, 8)})` : p.name)
      return { me: toHex(me), state: {
        me: person(0, of.people.find(p => equalBytes(p.key, me))?.name ?? 'You'), others: others.map((p, i) => person(i + 1, calls(p))),
        currency: { name, logId: toHex(logId), domainId, asset: toHex(asset) },
      } }
    },
    // The names that people have are the app's to know, and may come from any topic
    concerns: () => true,
    async send(id, _, sign) {
      const once = newOnce(), bytes = sign(once)
      if (bytes === null) return 'This can\'t be written as a payment'
      const body = IntentBody.decode(bytes), it: Sent = { once: body.once.id, name: prefixedHash(TX, bytes), factId: null, said: undefined, waits: null }
      sent.set(id, it)
      for (const old of [...sent.keys()].slice(0, -SENT)) sent.delete(old)
      it.factId = (await ledger.submit({ intent: { body, signatures: [null] } }, { commandId: toHex(it.once), keys: [identity.publicKey], approved: it.name })).factId
      return await new Promise((resolve, reject) => { it.waits = resolve; check(id, it).catch(reject) })
    },
    close: stop,
  }
}

/**
 * For the flagship Account + Rows/Offers app (`formal/pay/Account.lean`, Spec 19 §4):
 * - Queries live balances, finality cuts, and laid `RowTerms` offers directly from `LedgerSession`.
 * - Submits everyday payments and offers using the Guard Worker's scoped key.
 * - Escalates structural account asks (`body.asks.length > 0`, e.g. `setAllowance` with `forSigners`)
 *   through the passkey approval window (`about.escalate`) when configured.
 */
export const ofAccount = (about: (app: LogApplicationSession) => Promise<AccountAbout | null>): MakeWorld<WorkerContext> => ({ app, identity }, later) => {
  const ledger = LedgerSession.on(app), me = principalId(identity.publicKey), sent = new Map<string, Sent>()

  const became = async ({ once, name, factId }: Sent): Promise<string | null | undefined> => {
    if (factId === null) {
      const [{ mark }] = await ledger.read({ kind: 'mark', mark: { kind: 'once', onceId: once }, topic: topic('account', me) })
      return mark && equalBytes(mark.txId, name) ? null : undefined
    }
    const code = ledger.outcome(factId)
    return code === undefined || code === 'pending' ? undefined : code === 'accepted' ? null : WORDS[code] ?? `The ledger says ${code}`
  }
  const check = async (id: string, it: Sent): Promise<void> => {
    const why = await became(it)
    if (why !== undefined && why !== it.said) {
      it.said = why
      if (it.waits) { it.waits(why); it.waits = null } else await later(id, why)
    }
    if (it.factId !== null && ledger.status(it.factId) === 'final') sent.delete(id)
  }
  const stop = app.onChange(() => { for (const [id, it] of sent) check(id, it).catch(() => {}) })
  let lastAbout: AccountAbout | null = null

  return {
    async known() {
      const of = await ledger.refusal() === null ? await about(app) : null
      lastAbout = of
      if (!of) return null
      const { asset, name } = of.currency, { asset: qAsset, name: qName } = of.quoteCurrency
      const { logId, domainId } = await ledger.terms()
      const others = of.people.filter(p => !equalBytes(p.key, me)), keys = [me, ...others.map(p => p.key)]
      const asked = keys.map(owner => ({ kind: 'balance' as const, owner, resourceId: asset }))
      const [has, final, allRows] = await Promise.all([ledger.read(...asked), ledger.readFinal(...asked), ledger.rows({ owner: me, asset })])
      const person = (i: number, called: string) => ({ key: toHex(keys[i]!), id: toHex(keys[i]!), name: called, source: ['directory'] as const, has: nat(has[i]!), final: nat(final.kind === 'final' ? final.answers[i]! : 0n) })
      const calls = (p: { key: Uint8Array; name: string }) => (others.some(q => q !== p && q.name === p.name) ? `${p.name} (${toHex(p.key).slice(0, 8)})` : p.name)
      const offers = [...allRows.entries()]
        .filter(([, row]) => equalBytes(row.laid.terms.of, qAsset))
        .map(([rowId, row]) => ({
          rowId,
          give: nat(row.amount),
          wantMin: nat(row.laid.terms.least),
          days: row.laid.terms.until.kind === 'days' ? nat(row.laid.terms.until.number) : 1,
        }))
      const accountId = of.accountId ?? me
      const accountProgram = of.accountProgram ?? ledger.accountProgram ?? new Uint8Array(32)
      return {
        me: toHex(me),
        state: {
          me: person(0, of.people.find(p => equalBytes(p.key, me))?.name ?? 'You'),
          accountId: toHex(accountId),
          accountProgram: toHex(accountProgram),
          allowanceLimit: nat(of.allowanceLimit),
          others: others.map((p, i) => person(i + 1, calls(p))),
          currency: { name, logId: toHex(logId), domainId, asset: toHex(asset) },
          quoteCurrency: { name: qName, logId: toHex(logId), domainId, asset: toHex(qAsset) },
          offers,
        },
      }
    },
    concerns: () => true,
    async send(id, _, sign) {
      const once = newOnce(), bytes = sign(once)
      if (bytes === null) return 'This can\'t be written as a ledger transaction'
      const body = IntentBody.decode(bytes), it: Sent = { once: body.once.id, name: prefixedHash(TX, bytes), factId: null, said: undefined, waits: null }
      sent.set(id, it)
      for (const old of [...sent.keys()].slice(0, -SENT)) sent.delete(old)
      // Structural account asks escalate to the cross-origin passkey approval window when configured (Spec 19 §4)
      if (body.asks.length > 0 && lastAbout?.escalate) {
        const sig = await lastAbout.escalate(body)
        if (!sig) return 'Cancelled in the approval window'
        it.factId = (await ledger.submit({ intent: { body, signatures: [sig.signature] } }, { commandId: toHex(it.once), keys: [sig.publicKey], approved: it.name })).factId
      } else {
        it.factId = (await ledger.submit({ intent: { body, signatures: [null] } }, { commandId: toHex(it.once), keys: [identity.publicKey], approved: it.name })).factId
      }
      return await new Promise((resolve, reject) => { it.waits = resolve; check(id, it).catch(reject) })
    },
    close: stop,
  }
}
