import { type AuthorityAssertion, type AuthorityRegisters } from '@chronolog/peer-session';
/** The group of devices that govern a ledger together (`LedgerLogOptions.voters`). */
export declare const VOTERS: string;
export declare const voterGroup: (keys: readonly string[]) => AuthorityAssertion[];
/** How many of `n` voters must agree: more than two thirds. */
export declare const votersNeeded: (n: number) => number;
/**
 * What only the voters may do together (Spec 10 §2 goes through all that an owner holds):
 * - `govern`: the rules, the committee, the voters; `bind`: the programs; `seal`: freezing any of these for good;
 * - `admit`: letting keys in and out of the log and its groups;
 * - `write`: giving or taking the right to pay. Grants are judged by what the role holds, not by `admit`;
 * - `moderate`: banning a member, and withdrawing a payment that is not final.
 * Whoever held one of the last three alone could stop a member's payments.
 */
export declare const GATED: readonly ["admit", "bind", "govern", "moderate", "seal", "write"];
/**
 * The act that hands a log to its voters; nothing where it has none, or they govern it already. A person
 * counts once: several devices of one account are one voter. Every voter must belong to the log.
 */
export declare function handToVoters(regs: AuthorityRegisters): AuthorityAssertion[];
/**
 * What makes `keys` the voters from now on, and more than two thirds of them the number needed: for
 * `LedgerSession.propose`, with the committee that goes with them (`domain_finality`) in the same
 * proposal. A key that is new to the log is admitted by the same proposal (`admitAs`, before this).
 */
export declare function changeVoters(regs: AuthorityRegisters, keys: readonly string[]): AuthorityAssertion[];
