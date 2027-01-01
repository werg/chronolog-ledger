/**
 * For the Worker of a verified page with money of its own (Tendriller): what `Money` is about there. The money is a passkey's.
 * `RULES_PROGRAM`, `BOOK_PROGRAM` and `ACCOUNT_PROGRAM` are where a log has the ledger's rules, its money book and the program for accounts (`account.wasm`), and `ACCOUNT_ID` is what a ledger knows the latter by. They are
 * put here as the bundle is made (`programNames` in `../build.ts`). So the platform says which programs a page's ledger runs, and not its configuration.
 */
import type { LogApplicationSession } from '@chronolog/peer-session/log-service'
import { fromHex } from '@chronolog-ledger/core'
import type { MakeWorld } from '@chronolog/ui/device'
import { ofMoney, type Members } from '../money.js'
import type { WorkerContext } from '../worker.js'
import type { Verified } from './worker.js'

declare const RULES_PROGRAM: string, BOOK_PROGRAM: string, ACCOUNT_PROGRAM: string, ACCOUNT_ID: string
const hashOf = (ref: string): string => ref.slice('cas:sha256-'.length)

const program = async (app: LogApplicationSession, topic: string, hash: string): Promise<Uint8Array> => {
  const isPublic = app.content.visibilityFor(app.session.domainOf(topic)) === 'public'
  const bytes = await app.content.get(hash) ?? (isPublic ? null : await app.content.get({ hash, visibility: 'private' } as unknown as Parameters<typeof app.content.get>[0]))
  if (!bytes) throw new Error('The log of this page lacks a program of its ledger, or has another one than this host has. Its owner has to publish it again')
  return bytes
}

/** `currency` and `decimals`: `verified.currency` and `verified.decimals` of the page's configuration. `members`: the page's own list of people and invitations, and its ways of changing them. Each tab says which passkey is in use as it opens. */
export const moneyWorld = ({ module, topic, releases, currency, decimals }: Verified & { readonly currency: string }, members: Members): MakeWorld<WorkerContext> => ofMoney({
  currency, ...decimals === undefined ? {} : { decimals }, topic, programs: async app => ({ rules: await program(app, topic, hashOf(RULES_PROGRAM)), book: await program(app, topic, hashOf(BOOK_PROGRAM)) }), accounts: { id: fromHex(ACCOUNT_ID), program: app => program(app, topic, hashOf(ACCOUNT_PROGRAM)) }, members, page: { module, topic, releases } }, { key: null })
