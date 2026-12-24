import { build, buildModules, BUILT, contract } from '../packages/ledger-program/src/rust.js'

/** Builds the ledger's rules once before any suite starts, from the source as it is then. */
export default function (): void {
  build('-p', 'ledger-oracle')
  buildModules('ledger-module', 'ledger-worlds')
  contract('account')
  process.env[BUILT] = '1'
}
