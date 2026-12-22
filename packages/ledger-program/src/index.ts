export * from './crl-call.js'
export * from './kernel.js'
export * from './reducer.js'
export * from './state.js'
export * from './accounts.js'
export * from './capabilities.js'
export * from './conservation.js'
export * from './genesis.js'
export * from './imports.js'
export * from './rules.js'
export * from './view.js'
export * from './node-tables.js'
export * from './prove.js'
import { setDefaultTablesBackend } from './state.js'
import { prollyTablesBackend } from './node-tables.js'

// In Node the kernel's tables live in Chronolog's prolly over one process-wide memory CAS
setDefaultTablesBackend(prollyTablesBackend())
