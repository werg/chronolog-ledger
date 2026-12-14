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
// The finality certificate (final-cut inputs) is evidence-only: the reducer admits no exports, so
// it never hashes or verifies a certificate.
export const AUTHORITY_DOMAIN = 'authority'
export const LogAuthorityView = class { constructor() { absent('LogAuthorityView')() } }
export const bytesToHex = absent('bytesToHex')
export const hexToBytes = absent('hexToBytes')
export const casRef = absent('casRef')
export const parseCasRef = absent('parseCasRef')
export const computeCasHash = absent('computeCasHash')
export const computeFactId = absent('computeFactId')
export const computeGenesisLogId = absent('computeGenesisLogId')
export const decodeKernelCbor = absent('decodeKernelCbor')
export const encodeKernelCbor = absent('encodeKernelCbor')
export const decodeSignedFact = absent('decodeSignedFact')
export const encodeSignedFact = absent('encodeSignedFact')
export const verifySignedFact = absent('verifySignedFact')
export const buildProllyTree = absent('buildProllyTree')
export const prollyTreeRoot = absent('prollyTreeRoot')
export const rangeProllyEntries = absent('rangeProllyEntries')
export const verifyProllyProof = absent('verifyProllyProof')
export const createEmptyProllyTreeSync = absent('createEmptyProllyTreeSync')
export const getProllyEntrySync = absent('getProllyEntrySync')
export const mutateProllyTreeSync = absent('mutateProllyTreeSync')
export const rangeProllyEntriesSync = absent('rangeProllyEntriesSync')
