/** For the Worker of a verified page (Tendriller): Chronolog's, with what money adds to the page's configuration. What an app with money is about is in `./money.ts`. */
import type { Verified as Proved } from '@chronolog/ui/tendriller/worker'

export { ownedWorld, verifiedApp, type Members } from '@chronolog/ui/tendriller/worker'
export type { Role } from '@chronolog/ui/owner'
/** `verified` in a page's configuration. `currency`: what the page's own money is called, for an app that has some (`moneyWorld`). */
export interface Verified extends Proved { readonly currency?: string }
