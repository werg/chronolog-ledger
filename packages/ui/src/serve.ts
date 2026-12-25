/**
 * The tab's way to the Worker of a page whose app is proved. The app's own three calls go through and nothing else does: no writing, no binding, no files, no members. So whatever code
 * runs in the tab, all that it can bring onto the log is a command that the app sends for an event on its screen.
 */
import { LOG_OWNER_PROTOCOL, serveLogApplication, type LogApplicationSession, type LogOwnerPort } from '@chronolog/peer-session/log-service'
import type { provedApp } from './device.js'

export type Served = Awaited<ReturnType<ReturnType<typeof provedApp>>>
/** The first are what a client asks when it connects, and only read. */
const CALLS: ReadonlySet<string> = new Set(['snapshot', 'presence.list', 'presence.members', 'presence.state', 'peers.list', 'ext:app.open', 'ext:app.did', 'ext:app.close'])

/** Until the answer is called. */
export function serveApp(session: LogApplicationSession, port: LogOwnerPort, served: Served): () => void {
  const heard = new Map<(event: MessageEvent) => void, (event: MessageEvent) => void>()
  const only: LogOwnerPort = {
    postMessage: (message, transfer) => port.postMessage(message, transfer),
    addEventListener(type, listener) {
      const hear = (event: MessageEvent): void => {
        const { id, method } = (event.data ?? {}) as { readonly id?: unknown; readonly method?: unknown }
        if (typeof method !== 'string' || CALLS.has(method)) return listener(event)
        port.postMessage({ protocol: LOG_OWNER_PROTOCOL, id, ok: false, code: 'LOG_OWNER_METHOD_REFUSED', message: `${method} is not available here: only this page's app writes` })
      }
      heard.set(listener, hear); port.addEventListener(type, hear)
    },
    removeEventListener(type, listener) { const hear = heard.get(listener); if (hear) { heard.delete(listener); port.removeEventListener(type, hear) } },
    start: () => port.start?.(),
  }
  return serveLogApplication(session, only, { access: 'write', extensions: served as never })
}
