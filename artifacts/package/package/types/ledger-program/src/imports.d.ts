import { type ImportedRow, type ImportSource, type LedgerImport, type SignatureVerifier } from '../../core/src/index.js';
/** The entry of the source's tables a row is, and its value; null when the row says there is none. */
export declare function rowEntry(row: ImportedRow): {
    key: string;
    value: Uint8Array | null;
};
/**
 * Check what an import proves: its committee signed the state it names with more than two thirds of
 * its weight, and the row is an entry of that state's tables, or missing from them. Who the committee
 * is is not judged here: the predicate the import is for sees it.
 */
export declare function checkImport(x: LedgerImport, verifySignature: SignatureVerifier): void;
/** Whether the tree's codec threw because of the bytes it was given, and not because this host failed. */
export declare const isMalformedTree: (error: unknown) => boolean;
/** Whether the log's authority names the import's ledger and committee. */
export declare const isConfigured: ({ attestation: a }: LedgerImport, sources: readonly ImportSource[]) => boolean;
