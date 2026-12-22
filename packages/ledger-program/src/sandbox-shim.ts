// Stands in for `@chronolog/peer-session` (and `/kernel`) inside the reducer bundle. The ledger core
// imports Chronolog host helpers (anchor finality, finality certificates, prolly stores, ML-DSA over
// wasm) the reducer never calls: it verifies signatures through `chronolog:crypto`, keeps its tables
// through `chronolog:prolly`, and reads neither anchors nor certificates. Calling one is a bug. A name
// missing here fails the build.
const absent = (name: string) => (..._args: unknown[]): never => { throw new Error('ledger reducer: ' + name + ' is host-only') }
export const AnchorBook = class { constructor() { absent('AnchorBook')() } }
export const ContentAddressedStore = class { constructor() { absent('ContentAddressedStore')() } }
export const MemoryBytesStore = class { constructor() { absent('MemoryBytesStore')() } }
export const anchorStatementHash = absent('anchorStatementHash')
export const committeePolicy = absent('committeePolicy')
export const computeGenesisLogId = absent('computeGenesisLogId')
export const createEmptyProllyTreeSync = absent('createEmptyProllyTreeSync')
export const decideDomain = absent('decideDomain')
export const decodeKernelCbor = absent('decodeKernelCbor')
export const finalityCertificateRef = absent('finalityCertificateRef')
export const getProllyEntrySync = absent('getProllyEntrySync')
export const hexToBytes = absent('hexToBytes')
export const installMLDSA65Module = absent('installMLDSA65Module')
export const mldsa65PublicKeyFromSeedSync = absent('mldsa65PublicKeyFromSeedSync')
export const mutateProllyTreeSync = absent('mutateProllyTreeSync')
export const notaryPolicy = absent('notaryPolicy')
export const parseCasRef = absent('parseCasRef')
export const rangeProllyEntriesSync = absent('rangeProllyEntriesSync')
export const readFinalityCertificate = absent('readFinalityCertificate')
export const resolveSettlement = absent('resolveSettlement')
export const settlementPolicyProblem = absent('settlementPolicyProblem')
export const signAnchorStatement = absent('signAnchorStatement')
export const signMLDSA65Sync = absent('signMLDSA65Sync')
export const staticSignerSegments = absent('staticSignerSegments')
export const verifyAnchorStatement = absent('verifyAnchorStatement')
export const verifyFinalityCertificate = absent('verifyFinalityCertificate')
export const verifyMLDSA65Sync = absent('verifyMLDSA65Sync')
export const verifyProllyProof = absent('verifyProllyProof')
