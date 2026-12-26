/**
 * For the Worker of a verified page (Tendriller). It has the page's key and log, and runs the app that the log took in a Worker apart from both (`apart.ts`).
 */
import { ofTopic, provedApp, type MakeWorld, type WorkerContext } from '../device.js'
import { released } from '../release.js'

/** `verified` in a page's configuration: the app's module in Lean, its topic, and the topic of its releases. `currency`: what the page's own money is called, for an app that has some (`Ui.Together`). */
export interface Verified { readonly module: string; readonly topic: string; readonly releases: string; readonly currency?: string }

/** `world`: what the app is about if that is more than its topic, such as `moneyWorld`. */
export const verifiedApp = <C extends WorkerContext>(context: C, { module, topic, releases }: Verified, world: MakeWorld<C> = ofTopic(topic)) => provedApp(released(releases, module), world)(context)
