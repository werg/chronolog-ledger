export * from './crl-call.js'
export * from './kernel.js'
export * from './reducer.js'
export * from './state.js'
export * from './escrow.js'
export * from './node-tables.js'
import { setDefaultTablesBackend } from './state.js'
import { prollyTablesBackend } from './node-tables.js'

// In Node the kernel's tables live in Chronolog's prolly over one process-wide memory CAS
setDefaultTablesBackend(prollyTablesBackend())
