/**
 * The commands of `@chronolog/ui` for the ledger's own apps (`formal/pay`), tried over a ledger: `pnpm ui try Pay`, and so on for take, spec, release and page. What each does is in that package's README.
 *
 *   all   take, spec and release of each app that is here, as the tests read them, and the types of what goes to and from them (`src/schemas.ts`)
 */
import { writeFile } from 'node:fs/promises'
import { main } from '@chronolog/ui/cli'
import { APPS, at, overLedger, programs } from './apps.js'
import { wireTypes } from './wire.js'

const all = process.argv.length === 3 && process.argv[2] === 'all'
if (all) process.argv.push(...APPS)
// A page with money: what its currency is called is up to whoever has the page
await main({ over: async module => await overLedger(module), page: () => ({ currency: 'points' }) }, at('../../../formal/pay'))
if (all) await writeFile(at('../src/schemas.ts'), wireTypes(await programs()))
