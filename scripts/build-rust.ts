import { build, buildModules, BUILT } from '../packages/ledger-program/src/rust.js'

/** Builds the ledger's rules once before any suite starts, from the source as it is then. */
export default function (): void {
  build('-p', 'ledger-oracle')
  buildModules('ledger-module', 'ledger-oracle')
  process.env[BUILT] = '1'
}
