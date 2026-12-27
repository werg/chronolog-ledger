import { buildModule, BUILT } from '../packages/ledger-program/src/rust.js'

/** Builds the ledger's rules and the contracts once before any suite starts, from the source as it is then. */
export default function (): void {
  buildModule('rules', 'ledger-module')
  buildModule('contracts', 'account')
  process.env[BUILT] = '1'
}
