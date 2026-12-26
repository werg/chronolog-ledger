/**
 * For the Worker of a verified page with money of its own (Tendriller): what `Money` is about there. The money is a passkey's.
 * `LEDGER_PROGRAM` is the hash of the ledger's program, put here as the bundle is made. So the platform says which program a page's ledger runs, and not its configuration.
 */
import type { LogApplicationSession } from '@chronolog/peer-session/log-service'
import type { MakeWorld } from '@chronolog-ledger/ui/device'
import type { Verified } from '@chronolog-ledger/ui/tendriller'
import { ofMoney, type Members } from '../money.js'
import type { WorkerContext } from '../worker.js'

declare const LEDGER_PROGRAM: string

const program = async (app: LogApplicationSession, topic: string): Promise<Uint8Array> => {
  const hash = LEDGER_PROGRAM.slice('cas:sha256-'.length), isPublic = app.content.visibilityFor(app.session.domainOfTopic(topic)) === 'public'
  const bytes = await app.content.get(hash) ?? (isPublic ? null : await app.content.get({ hash, visibility: 'private' } as unknown as Parameters<typeof app.content.get>[0]))
  if (!bytes) throw new Error('The log of this page has no ledger\'s program, or another one than this host has. Its owner has to publish it again')
  return bytes
}

/** `currency`: `verified.currency` of the page's configuration. `members`: the page's own list of people, and its way of removing one. Each tab says which passkey is in use as it opens. */
export const moneyWorld = ({ topic, currency }: Verified & { readonly currency: string }, members: Members): MakeWorld<WorkerContext> => ofMoney({ currency, topic, program: app => program(app, topic), members }, { key: null })
