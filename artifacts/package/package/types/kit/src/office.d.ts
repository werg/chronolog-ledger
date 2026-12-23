import { type Guarding } from './codec.js';
import type { NewOutput } from './intent.js';
/**
 * What a role holds. An office is a treasury whose members are whoever has a role on the log: money,
 * or a power such as minting, that the log's administrators can use, two of them together if
 * `threshold` says so. Who they are is the log's authority's to say, so someone who is given the role
 * can act from then on, and someone who loses it, or whose device is revoked, cannot. Whoever can
 * grant the role therefore decides about what the office holds.
 *
 * It is used like a treasury: `spendTreasury`, `asTreasury`, `accountOf`, and `approve` for
 * those who agree apart. The role is judged when the transition is made, not when an approval was
 * signed. The binding must name the role (`LedgerProgramConfig.roles`), or nobody has it.
 */
export interface OfficeTerms {
    role: string;
    threshold: bigint;
}
export declare const OFFICE_ERRORS: Readonly<Record<number, string>>;
export declare const OfficeDatumTy: import("../../crl-ref/src/index.js").Ty;
export declare const office: import("../../crl-ref/src/index.js").Program, OFFICE_REF: import("../../core/src/index.js").CasRef;
/** An output that holders of `role` can spend. It may hold a capability: then the office is its holder. */
export declare const officeOf: (t: OfficeTerms, holds: Pick<NewOutput, "resources" | "capability">) => NewOutput;
export declare const readOffice: (object: Guarding) => OfficeTerms | null;
