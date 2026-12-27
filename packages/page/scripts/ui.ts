/**
 * The commands of `@chronolog/ui` for the ledger's own apps (`formal/pay`), tried over a ledger: `pnpm ui try Pay`, and so on for take, spec, release and page. What each does is in that package's README.
 *
 *   all                   take, spec and release of each app that is here, as the tests read them
 *   tendriller <folder>   what Tendriller has of the package and of the ledger (its docs/tutorial/shared/vendor/verified-app)
 */
import { main } from '@chronolog/ui/cli'
import { APPS, at, beside, overLedger } from './apps.js'

if (process.argv.length === 3 && process.argv[2] === 'all') process.argv.push(...APPS)
// A page with money: what its currency is called is up to whoever has the page
await main({ over: async module => await overLedger(module), page: () => ({ currency: 'points' }), beside }, at('../../../formal/pay'))
