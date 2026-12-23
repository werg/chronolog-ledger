import { type Bytes32, type CommitteeConfig, type ExecutionSignable, type ImportedRow, type LedgerImport, type SettlementQC } from '../../core/src/index.js';
import type { LedgerState } from './state.js';
/** A state of a ledger and its committee's signatures over it: what every import from that state shares. */
export interface CertifiedState {
    readonly attestation: ExecutionSignable;
    readonly certificate: SettlementQC;
    readonly committee: CommitteeConfig;
}
/** A row of a certified state, or that it is missing there, ready to use on another ledger. `state` holds that state's tables. Host only. */
export declare function proveRow(state: LedgerState, certified: CertifiedState, row: ImportedRow): Promise<LedgerImport>;
/** An object of `state`, the certified one. */
export declare function proveObject(state: LedgerState, certified: CertifiedState, objectId: Bytes32): Promise<LedgerImport>;
/** What an account holds in `state`, the certified one. */
export declare function proveBalance(state: LedgerState, certified: CertifiedState, principalId: Bytes32, resourceId: Bytes32): Promise<LedgerImport>;
