/**
 * For the Worker(s) of a verified page (Tendriller).
 * Supports both on-log releases (`released`) and device-local alternative UIs (`localVerified`),
 * and exports the typed MessagePort bridge (`serveGuardPort`, `createAppWorkerHost`) for
 * three-context isolation (Tab / App Worker / Guard Worker).
 */
import { localVerified, ofTopic, provedApp, type MakeWorld, type WorkerContext } from '../device.js'
import { released } from '../release.js'
import { createAppWorkerHost, serveGuardPort, type AppToGuard, type GuardToApp } from '../workers.js'

/** `verified` in a page's configuration. */
export interface Verified {
  readonly module: string
  readonly topic?: string
  readonly ledger?: boolean
  readonly releases: string
}

export const verifiedApp = (
  context: WorkerContext,
  { module, topic, releases }: Verified,
  world?: MakeWorld<WorkerContext>,
) => {
  const makeWorld = world ?? (topic ? ofTopic(topic) : null)
  if (!makeWorld) throw new Error(`Verified app ${module} needs a topic or a custom world (e.g. ledger)`)
  return provedApp(released(releases, module), makeWorld)(context)
}

export { createAppWorkerHost, localVerified, serveGuardPort }
export type { AppToGuard, GuardToApp }
