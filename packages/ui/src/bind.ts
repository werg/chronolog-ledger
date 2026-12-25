import type { LogApplicationSession } from '@chronolog/peer-session/log-service'

/**
 * The topic runs these rules from here on (`AppMade.reducer`), on every device. An owner's or administrator's to do, and nothing if it runs them already. The state stays.
 * It takes only what an app sent, and nothing that other code of a page does (`approves`, of Chronolog after 0.5.0; an older one doesn't know it and takes both).
 */
export async function bindRules(app: LogApplicationSession, topic: string, reducer: string): Promise<void> {
  const put = await app.content.put(new TextEncoder().encode(reducer), { visibility: 'public' })
  if (!('hash' in put)) throw new Error('A program is public')
  const module = `cas:sha256-${put.hash}`
  // The log's service has to hold it before anybody is told to run it
  if (app.content.unpublished > 0) await app.sync()
  const bound = { topic, module, config: { approves: true } }
  if (app.session.bindings().some(b => b.topics.includes(topic))) await app.rebindTopic(bound)
  else await app.bindTopic(bound)
}
