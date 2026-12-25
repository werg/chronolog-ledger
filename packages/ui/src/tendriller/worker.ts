/** For the Worker of a verified page (Tendriller). The page says which app; the log has it, and took it only with its proof. */
import { ofTopic, provedApp, type WorkerContext } from '../device.js'
import { released } from '../release.js'

/** `verified` in a page's configuration. */
export interface Verified { readonly module: string; readonly topic: string; readonly releases: string }
export const verifiedApp = (context: WorkerContext, { module, topic, releases }: Verified) => provedApp(released(releases, module), ofTopic(topic))(context)
