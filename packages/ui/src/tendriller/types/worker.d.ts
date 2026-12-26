import type { LogApplicationSession } from '@chronolog/peer-session/log-service'
/** `verified` in a page's configuration: the app's module in Lean, its topic or ledger flag, and the release topic. */
export interface Verified {
  readonly module: string
  readonly topic?: string
  readonly ledger?: boolean
  readonly releases: string
}
export interface WorkerContext { readonly app: LogApplicationSession }
/** All that the tab may call, and what it is told (App isolated behind MessagePort; Guard backed by Rattle `guard.wasm`). */
export function verifiedApp(context: WorkerContext, verified: Verified, world?: unknown, options?: unknown): Promise<{
  readonly methods: Readonly<Record<string, (...args: never[]) => unknown>>
  subscribe(tell: (message: unknown) => void): () => void
  close(): void
}>
export function serveAppWorkerPort(lean: unknown, port: MessagePort): void
export function createIsolatedPair(lean: unknown, portForGuard: MessagePort, portForApp: MessagePort): unknown
export function localVerified(verified: { readonly code: string }, load: (code: string) => Promise<unknown>): unknown
