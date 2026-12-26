/**
 * For the Worker of a verified page (Tendriller). It has the page's key and log, and runs the app that the log took in a Worker apart from both (`apart.ts`).
 */
import { ofTopic, provedApp, type WorkerContext } from '../device.js'
import { released } from '../release.js'

/** `verified` in a page's configuration: the app's module in Lean, its topic, and the topic of its releases. */
export interface Verified { readonly module: string; readonly topic: string; readonly releases: string }

export const verifiedApp = (context: WorkerContext, { module, topic, releases }: Verified) => provedApp(released(releases, module), ofTopic(topic))(context)
