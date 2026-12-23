import { type CborVal } from './cbor.js';
import { type VersionedObject } from './transition.js';
import { type U256 } from './u256.js';
import type { Bytes32, CommitteeConfig, ExecutionSignable, SettlementQC } from './types.js';
/** What an import shows of another ledger's state. */
export type ImportedRow = {
    readonly kind: 'object';
    readonly object: VersionedObject;
}
/** What an account holds; never zero, since an empty account has no row. */
 | {
    readonly kind: 'account';
    readonly principalId: Bytes32;
    readonly resourceId: Bytes32;
    readonly balance: U256;
}
/** That nobody has used up `importId` there for `actor` (`importKey`). */
 | {
    readonly kind: 'unused';
    readonly actor: Bytes32;
    readonly importId: Bytes32;
};
/**
 * Something of another ledger, with what convinces this one of it: the state a committee signed
 * (`attestation`, `certificate`) and the path from that state's tables root to the row, or to the
 * gap where it would be. Anyone may carry an import; it needs no trust in who does. The committee
 * comes with it and may be anyone's: whether to believe it is for the predicate that acts on it.
 */
export interface LedgerImport {
    readonly attestation: ExecutionSignable;
    readonly certificate: SettlementQC;
    readonly committee: CommitteeConfig;
    readonly row: ImportedRow;
    /** Chronolog's `encodeProllyProof`. */
    readonly proof: Uint8Array;
}
/**
 * A ledger and the committee a log's authority believes about its state. Part of the binding's
 * signed config. It admits nothing by itself: a predicate sees whether an import is from one of
 * these (`configured`), and may ask for that instead of naming a committee.
 */
export interface ImportSource {
    readonly logId: Bytes32;
    readonly domainId: string;
    readonly committeeConfigHash: Bytes32;
}
export declare const IMPORT = "chronolog-ledger/import/v2";
/**
 * What an import is called, whichever committee and signatures prove it. The preimage is one
 * CBOR map, so a predicate can compute it (`importIdOf` in the kit).
 */
export declare const importId: (sourceLogId: Bytes32, sourceDomainId: string, row: ImportedRow, throughMs: bigint) => Bytes32;
export declare const importIdOf: (x: LedgerImport) => Bytes32;
export declare const encodeLedgerImport: (x: LedgerImport) => CborVal;
export declare const decodeLedgerImport: (v: CborVal | Uint8Array) => LedgerImport;
