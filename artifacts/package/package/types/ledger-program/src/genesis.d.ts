import { type Bytes32, type ResourceDescriptor, type VersionedObject, type Withdrawal } from '../../core/src/index.js';
import { type Program } from '../../crl-ref/src/index.js';
import { type LedgerStateJson } from './state.js';
/** What a ledger starts from: the predicates it may run, resource definitions, objects and account balances. All optional. */
export interface LedgerGenesis {
    logId: Bytes32;
    domainId: string;
    programs?: readonly Program[];
    resources?: readonly ResourceDescriptor[];
    objects?: readonly VersionedObject[];
    accounts?: readonly Withdrawal[];
}
/**
 * Validate a genesis and return the binding's initial ledger state. The binder runs it before signing
 * the `bind`; every replica checks the signed state with `isGenesisState`.
 */
export declare function genesisState(genesis: LedgerGenesis): LedgerStateJson;
/**
 * Whether `state` is what `genesisState` makes of some genesis of this ledger: the one it describes,
 * validated and built again. Anything else could hold value nobody issued.
 */
export declare function isGenesisState(state: unknown, logId: Bytes32, domainId: string): boolean;
