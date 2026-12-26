import type { LogApplicationSession } from '@chronolog/peer-session/log-service'
/** `verified` in a page's configuration: the app's module in Lean, its topic or ledger flag, and the release topic. */
export interface Verified {
  readonly module: string
  readonly topic?: string
  readonly ledger?: boolean
  readonly releases: string
}
export interface WorkerContext { readonly app: LogApplicationSession }
/** All that the tab may call, and what it is told (the app itself runs in a Worker apart from this one). */
export function verifiedApp(context: WorkerContext, verified: Verified, world?: unknown): Promise<{
  readonly methods: Readonly<Record<string, (...args: never[]) => unknown>>
  subscribe(tell: (message: unknown) => void): () => void
  close(): void
}>
export function localVerified(verified: { readonly code: string }, load: (code: string) => Promise<unknown>): unknown
