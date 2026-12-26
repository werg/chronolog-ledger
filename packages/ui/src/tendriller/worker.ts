/**
 * For the Guard Worker of a verified page (Tendriller).
 * Supports both on-log releases (`released`) and device-local alternative UIs (`localVerified`),
 * runs every command decision through the embedded Rattle-proved `guard.wasm`, and isolates the
 * App behind a `MessagePort` (`GuardWorkerController` + `serveAppWorkerPort`).
 */
import { localVerified, ofTopic, provedApp, type MakeWorld, type ProvedAppOptions, type WorkerContext } from '../device.js'
import { released } from '../release.js'
import { createIsolatedPair, GuardWorkerController, serveAppWorkerPort, type AppToGuard, type GuardToApp } from '../workers.js'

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
  options?: ProvedAppOptions,
) => {
  const makeWorld = world ?? (topic ? ofTopic(topic) : null)
  if (!makeWorld) throw new Error(`Verified app ${module} needs a topic or a custom world (e.g. ledger)`)
  return provedApp(released(releases, module), makeWorld, options)(context)
}

export { createIsolatedPair, GuardWorkerController, localVerified, serveAppWorkerPort }
export type { AppToGuard, GuardToApp, MakeWorld, ProvedAppOptions, WorkerContext }
