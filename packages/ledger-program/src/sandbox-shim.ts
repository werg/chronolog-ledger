// Stands in for `@chronolog/peer-session` inside the reducer bundle. The ledger core imports a few
// Chronolog host helpers (anchor finality, ML-DSA over wasm) the reducer never calls: the reducer
// verifies signatures through `chronolog:crypto` and reads no anchors. Calling one is a bug.
const absent = (name: string) => (..._args: unknown[]): never => { throw new Error('ledger reducer: ' + name + ' is host-only') }
export const AnchorBook = class { constructor() { absent('AnchorBook')() } }
export const decideDomain = absent('decideDomain')
export const quorumOf = absent('quorumOf')
export const resolveSettlement = absent('resolveSettlement')
export const settlementPolicyProblem = absent('settlementPolicyProblem')
export const committeePolicy = absent('committeePolicy')
export const notaryPolicy = absent('notaryPolicy')
export const signAnchorStatement = absent('signAnchorStatement')
export const verifyAnchorStatement = absent('verifyAnchorStatement')
export const anchorStatementHash = absent('anchorStatementHash')
export const installMLDSA65Module = absent('installMLDSA65Module')
export const mldsa65PublicKeyFromSeedSync = absent('mldsa65PublicKeyFromSeedSync')
export const signMLDSA65Sync = absent('signMLDSA65Sync')
export const verifyMLDSA65Sync = absent('verifyMLDSA65Sync')
