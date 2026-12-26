/**
 * Three-context Web Worker isolation (Spec 19 §3):
 *
 *   [ Tab: screen.ts + seen.ts ]
 *        │  (rendered Nodes, gestures, Guard Top-Layer sheet confirmations)
 *        ▼
 *   [ App Worker ]  ◀── isolated Worker running Model / view / next (NO keys, NO log writes)
 *        │  (MessagePort: candidate commands + gestureId + drawn + seen)
 *        ▼
 *   [ Guard Worker ] ◀── isolated Worker holding key + CommandGuard (means) + log session
 *
 * This file defines the typed protocol between the App Worker and Guard Worker so any host
 * (Tendriller, try.ts, or a custom client) can run them in two distinct Worker threads.
 */
import type { AppModule, Node, PlaceKind, Sentence } from './app.js'
import { LiveApp, type Did, type Known, type PendingSheet, type Shown } from './device.js'
import { CommandGuard, type Sign } from './guard.js'
import type { Data } from './translate.js'

/** Messages from App Worker → Guard Worker (NEVER carries signing authority; only proposes candidate commands). */
export type AppToGuard =
  | { readonly type: 'means.batch'; readonly id: number; readonly known: Known; readonly items: readonly { readonly at: string; readonly kind: PlaceKind; readonly command: Data }[] }
  | { readonly type: 'send.check'; readonly id: number; readonly tab: string; readonly gestureId: number; readonly drawn: number; readonly current: Known; readonly seenState: Known; readonly kind: PlaceKind; readonly command: Data; readonly seenWords: readonly string[] }
  | { readonly type: 'sheet.confirm'; readonly id: number; readonly tab: string; readonly sheetId: string; readonly gestureId: number; readonly current: Known; readonly seenWords: readonly string[] }
  | { readonly type: 'sheet.cancel'; readonly tab: string; readonly sheetId: string }

/** Messages from Guard Worker → App Worker. */
export type GuardToApp =
  | { readonly type: 'means.result'; readonly id: number; readonly sentences: Readonly<Record<string, Sentence | null>> }
  | { readonly type: 'send.result'; readonly id: number; readonly ok: boolean; readonly reason?: string; readonly unread?: readonly string[]; readonly sheet?: PendingSheet }
  | { readonly type: 'state.told'; readonly known: Known }
  | { readonly type: 'command.answered'; readonly tab: string; readonly command: Data; readonly why: string | null }

/**
 * Host side of the **Guard Worker**: listens on a `MessagePort` from the App Worker, evaluates `means`,
 * enforces one-gesture-one-command and Top-Layer sheets, and forwards ONLY Guard-approved commands to `onApproved`.
 */
export function serveGuardPort(
  lean: AppModule,
  port: Pick<MessagePort, 'postMessage' | 'addEventListener'>,
  onApproved: (tab: string, command: Data, sign: Sign) => Promise<void>,
): CommandGuard {
  const guard = new CommandGuard(lean)
  port.addEventListener('message', (event: MessageEvent<AppToGuard>) => {
    const msg = event.data
    if (msg.type === 'means.batch') {
      const sentences: Record<string, Sentence | null> = {}
      for (const item of msg.items) {
        const s = guard.means(msg.known, item.command)
        sentences[item.at] = s && s.kind === item.kind ? s : null
      }
      port.postMessage({ type: 'means.result', id: msg.id, sentences } satisfies GuardToApp)
    } else if (msg.type === 'send.check') {
      const res = guard.check(msg)
      if (res.ok) {
        port.postMessage({ type: 'send.result', id: msg.id, ok: true } satisfies GuardToApp)
        void onApproved(msg.tab, res.command, res.sign)
      } else {
        port.postMessage({
          type: 'send.result', id: msg.id, ok: false, reason: res.reason,
          ...(res.unread ? { unread: res.unread } : {}),
          ...(res.sheet ? { sheet: res.sheet } : {}),
        } satisfies GuardToApp)
      }
    } else if (msg.type === 'sheet.confirm') {
      const res = guard.confirmSheet(msg)
      if (res.ok) {
        port.postMessage({ type: 'send.result', id: msg.id, ok: true } satisfies GuardToApp)
        void onApproved(msg.tab, res.command, res.sign)
      } else {
        port.postMessage({ type: 'send.result', id: msg.id, ok: false, reason: res.reason, ...(res.unread ? { unread: res.unread } : {}) } satisfies GuardToApp)
      }
    } else if (msg.type === 'sheet.cancel') {
      guard.cancelSheet(msg.tab, msg.sheetId)
    }
  })
  return guard
}

/**
 * Host side of the **App Worker**: runs `LiveApp` in an isolated Worker with NO signing key and NO log session,
 * delegating every command check to the Guard Worker over `guardPort`.
 */
export function createAppWorkerHost(
  lean: AppModule,
  initial: Known,
  guardPort: Pick<MessagePort, 'postMessage' | 'addEventListener'>,
  emitToTab: (shown: Shown) => void,
) {
  let reqId = 0
  const waiting = new Map<number, (msg: GuardToApp) => void>()
  guardPort.addEventListener('message', (event: MessageEvent<GuardToApp>) => {
    const msg = event.data
    if (msg.type === 'means.result' || msg.type === 'send.result') {
      const resolve = waiting.get(msg.id)
      if (resolve) { waiting.delete(msg.id); resolve(msg) }
    } else if (msg.type === 'state.told') {
      live.told(msg.known)
      push('main')
    } else if (msg.type === 'command.answered') {
      live.answered(msg.command, msg.why)
      push(msg.tab)
    }
  })
  const rpc = (msg: AppToGuard & { readonly id: number }): Promise<GuardToApp> =>
    new Promise(resolve => { waiting.set(msg.id, resolve); guardPort.postMessage(msg) })

  const live = new LiveApp(lean, initial)
  let prevPlaces = new Map<string, Node>()
  let answered = 0
  let trouble: string | null = null

  const push = (tab: string): void => {
    const { drawn, places, top } = live.draw()
    const changed: Record<string, Node> = {}
    for (const [at, node] of places) changed[at] = node
    const gone = [...prevPlaces.keys()].filter(at => !places.has(at))
    prevPlaces = new Map(places)
    emitToTab({ tab, drawn, answered, top, changed, gone, sheet: live.pendingSheet, trouble, newer: false })
  }

  return {
    open(tab: string): void { push(tab) },
    async did(tab: string, count: number, did: Did): Promise<boolean> {
      const res = live.did(did, tab, count)
      if (!res) { answered = Math.max(answered, count); push(tab); return false }
      if (res.kind === 'local') { answered = Math.max(answered, count); trouble = null; push(tab); return true }
      if (res.kind === 'unread') { answered = Math.max(answered, count); trouble = `Nothing was sent, because this could not be read there: ${res.unread.join(', ')}`; push(tab); return false }
      if (res.kind === 'sheet') { answered = Math.max(answered, count); trouble = null; push(tab); return true }
      // Forward the command to the isolated Guard Worker over the MessagePort
      const id = ++reqId
      const reply = await rpc({
        type: 'send.check', id, tab, gestureId: count, drawn: did.drawn, current: initial, seenState: initial,
        kind: 'action', command: res.command, seenWords: did.seen,
      })
      answered = Math.max(answered, count)
      trouble = reply.type === 'send.result' && !reply.ok && reply.unread ? `Nothing was sent, because this could not be read there: ${reply.unread.join(', ')}` : null
      push(tab)
      return reply.type === 'send.result' && reply.ok
    },
  }
}
