/// <reference lib="dom" />
/** The tab of `try.ts`: both people's screens beside each other, over one Worker. */
import { connectLogApplication, type LogOwnerPort } from '@chronolog/peer-session/log-service'
import type { Ask } from './try.js'
import { show, type Library } from './web/index.js'

export async function tryPage(worker: Worker, elements: readonly [Element, Element], library: Library): Promise<void> {
  await Promise.all(elements.map(async (element, i) => {
    const { port1, port2 } = new MessageChannel()
    worker.postMessage({ person: i as 0 | 1, port: port2 } satisfies Ask, [port2])
    await show(element, await connectLogApplication(port1 as unknown as LogOwnerPort), library)
  }))
}
