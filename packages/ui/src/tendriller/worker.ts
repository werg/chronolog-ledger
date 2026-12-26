/**
 * For the Worker of a verified page (Tendriller). It has the page's key and log, and runs the app that the log took, or one that this device checked itself (`localVerified`), in a Worker
 * apart from both (`apart.ts`).
 */
import { localVerified, ofTopic, provedApp, type MakeWorld, type WorkerContext } from '../device.js'
import { released } from '../release.js'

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

export { localVerified }
export type { MakeWorld, WorkerContext }
