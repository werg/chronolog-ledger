/**
 * The ledger on a Chronolog page log: a thin layer over `LogSession`, whether this process holds the
 * replica itself (`openLedger`) or an app's page does (`LedgerSession.on`, its application session). Chronolog orders the facts,
 * authenticates authors, folds, decides finality (from anchors, or by the domain's certified batches)
 * and checkpoints the log; the ledger
 * contributes one pinned program (the bundled transition kernel, `@chronolog-ledger/ledger-program`)
 * on its domain's `ledger` topic, and the closed `chronolog/effects` program on the same domain for
 * what settled transitions release to the outside. Predicates run on the pinned CRL interpreter, which the log's registry names
 * (`ledgerRegistration`) and the ledger domain lists in its `uses`.
 *
 * Writes apply provisionally at once (`submit` returns the provisional outcome); finality is opt-in
 * (`status`, `readFinal`, `finalRelease`). Replicas sync peer to peer (`reconcilePeerSessions`).
 */
import { type AuthorityAssertion, type DomainLogGenesis, type LogApplicationSession, type LogSession } from '@chronolog/peer-session';
import type { ContentAddressedStore } from '@chronolog/peer-session/kernel';
import { type VerifiedEffectRelease } from '@chronolog/peer-session/effects';
import { type GrantRecord, type IntentBody, type LedgerImport, type ResourceDescriptor, type SignedStatement, type TransitionIntent, type VersionedObject } from '../../core/src/index.js';
import { LedgerState, type EffectIntention, type LedgerGenesis, type LedgerProgramConfig, type LedgerStateJson, type TransitionPayload } from '../../ledger-program/src/index.js';
import { type ObjectFilter } from './object-index.js';
/** The ledger domain's `factFuel`: room for the largest transition with its predicates in wasm. CRL statement fuel (the binding's `maxFuel`) binds first. */
export declare const LEDGER_FACT_FUEL = 5000000;
/** Builtins the ledger binding enables, at the versions Chronolog's runtime manifest pins. */
export declare const LEDGER_BUILTINS: Readonly<Record<string, string>>;
export type { ObjectFilter } from './object-index.js';
export { LEDGER_DOMAIN, ledgerPageTopics } from './topics.js';
/** Content every replica's CAS must hold before it folds the ledger domain (`loadLedgerContent` in Node; a page ships it). */
export interface LedgerContent {
    readonly program: Uint8Array;
    readonly interpreter: Uint8Array;
}
/** The registry name of the CRL interpreter, and the byte ABI it implements. */
export declare const CRL_REGISTRY_NAME = "crl";
export declare const CRL_PROFILE = "chronolog-ledger/crl/v1";
/**
 * What a log's authority domain states so a ledger can run in `domain`: the CRL interpreter as a
 * registry entry, and the entry among the programs the domain uses. With `seal`, nobody changes
 * either afterwards. Part of the genesis authority (`createLedgerLog`), or an owner's act on an
 * existing log (`LedgerSession.register`). `uses` is what the domain used so far: it must keep naming
 * the verifier that makes the domain final.
 */
export declare function ledgerRegistration(domain: string, options?: {
    readonly ref?: string;
    readonly uses?: readonly string[];
    readonly seal?: boolean;
}): AuthorityAssertion[];
/** The ledger an intent is for, and the authority cut it names. */
export interface LedgerRef {
    readonly logId: Uint8Array;
    readonly domainId: string;
    readonly authorityCutMs: bigint;
}
/** One signed ledger transition and what it brings with it. */
export interface LedgerTransition {
    readonly intent: TransitionIntent;
    /** ML-DSA-65 public keys of the required signers and the statements' signers. */
    readonly keys: readonly Uint8Array[];
    /** The signed statements the intent names, in its order. */
    readonly statements?: readonly SignedStatement[];
    /** The objects of other ledgers the intent names, in its order. */
    readonly imports?: readonly LedgerImport[];
    /** What shows the findings among the statements (`encodeEvidence`), in their order. */
    readonly evidence?: readonly Uint8Array[];
}
/** What the first state may take of the fact that binds it, whose rows are hex there: under 1 MiB of rows. The rest of the fact is small. */
export declare const MAX_GENESIS_BYTES: number;
export declare function transitionPayload(t: LedgerTransition): TransitionPayload;
/** The message a required signer signs for `body`: the 32-byte signature payload. A statement's signers sign its digest itself. */
export declare const intentMessage: (body: IntentBody) => Uint8Array<ArrayBufferLike>;
export interface SubmitResult {
    readonly factId: string;
    /** `accepted` or the refusal code, provisionally: final once `status(factId)` is `final`. `pending` while this replica lacks something the fact needs. */
    readonly outcome: string;
    /** Chronolog's full refusal reason, when refused. */
    readonly detail?: string;
    /** Effect ids the transition intends and the same fact releases (to `destination`). */
    readonly effects: readonly string[];
}
/**
 * Two histories of one ledger, each certified by its committee. It takes members with a third of the
 * weight or more who lie (on a crash-tolerant committee or with one orderer, a single one).
 */
export interface Dispute {
    /** False while the log's governance has not said which history goes on. True once it named the other one: this replica must start again with an empty store. */
    readonly lost: boolean;
    /** The first batch the histories differ in. */
    readonly fromHeight: number;
    /** The members (keys, hex) who signed both; the two certificates that prove it are in `session.finality(domain).sequence.conflicts`. */
    readonly signers: readonly string[];
    /** What this replica had shown as final since then, and with which outcome. None of it is final now. */
    readonly facts: readonly {
        readonly factId: string;
        readonly outcome: string;
    }[];
}
export type Part = {
    readonly topic: string;
    readonly command: string;
    readonly input: unknown;
};
export type Write = {
    readonly commandId: string;
    readonly authorTimeMs?: number;
};
/** The replica a ledger runs on, and the only two things its kinds do differently. */
export interface LedgerHost {
    readonly session: LogSession;
    readonly genesis: DomainLogGenesis;
    readonly cas: ContentAddressedStore;
    /** The ledger topic's state if `part` were written now, or null when it would be refused. */
    preview(part: Part, write: Write): Promise<unknown>;
    /** Author the parts as one fact and return its id once it is folded here, provisionally. */
    write(parts: readonly [Part, ...Part[]], write: Write): Promise<string>;
}
/** A resource this ledger defines, and how much of it circulates. */
export interface Asset {
    readonly definition: ResourceDescriptor;
    readonly circulating: bigint;
}
/** A capability someone was given over another's belongings, and what is left of it. */
export interface Allowance {
    readonly object: VersionedObject;
    readonly record: GrantRecord;
    readonly ended: boolean;
}
export declare class LedgerSession {
    private readonly host;
    readonly domain: string;
    readonly refs: {
        readonly program: string;
        readonly interpreter: string;
    };
    readonly session: LogSession;
    readonly cas: ContentAddressedStore;
    private readonly index;
    private constructor();
    /**
     * Why this replica must not follow the ledger domain, or null. Chronolog itself refuses a domain
     * whose lane or finality verifier it does not implement; what is left is the ledger's: the log's
     * registry must name the interpreter this replica runs, the domain must list it, and the `ledger`
     * topic must be, and always have been, bound to this ledger program for this log and domain, from
     * a genesis the program's own rules accept. Whoever may bind can therefore start a ledger, but not
     * one with value nobody issued. Checked on what the authority domain holds now, or held at `cutMs`.
     * A replica without the authority facts refuses too: it never follows a domain unchecked. One that
     * started from an authority checkpoint checks the bindings from there on. Codes:
     * `INTERPRETER_UNREGISTERED`, `INTERPRETER_UNLISTED`, `INTERPRETER_UNSUPPORTED`,
     * `LEDGER_PROGRAM_UNSUPPORTED`, `LEDGER_CONFIG_INVALID`, `LEDGER_GENESIS_INVALID`.
     */
    registrationRefusal(cutMs?: number): string | null;
    private judged;
    /** Every binding of the ledger topic in the authority domain's history that this replica refuses, oldest first. */
    private bindingRefusals;
    private bindingRefusal;
    /** Throw the refusal unless this replica can follow the ledger domain (at `cutMs`). */
    requireRegistered(cutMs?: number): void;
    /** Register the ledger's interpreter on a log not made by `createLedgerLog` (`ledgerRegistration`; needs `govern`). */
    register(options?: Parameters<typeof ledgerRegistration>[1]): Promise<void>;
    /** An authority act. Where the log has a service, that must hold what the act names first. */
    private act;
    /**
     * The ledger of an app's page. The page's log reserves a domain for it (`ledgerPageTopics`); an
     * owner then registers the interpreter and binds the ledger once (`register`, `bind`). Every
     * device needs the content: it is what its replica checks the binding against.
     */
    static on(app: LogApplicationSession, options: {
        readonly content: LedgerContent;
        readonly domain?: string;
    }): Promise<LedgerSession>;
    /** The ledger of any replica; `openLedger` makes the ones this process holds itself. */
    static over(host: LedgerHost, options: {
        readonly content: LedgerContent;
        readonly domain?: string;
    }): Promise<LedgerSession>;
    /**
     * Put a program module (an ES module source) into this replica's CAS and return its ref. Each
     * replica that folds the topic needs it.
     * TODO(upstream: peer CAS fetch over the fact protocol; then fetch bound modules from peers).
     */
    putModule(source: string): Promise<string>;
    /** Bind `topic` of `domain` to a pinned module (an authority act: `bind`, owner or admin). */
    bindModule(params: {
        domain: string;
        topic: string;
        source: string;
        exportName?: string;
        initialState?: unknown;
        config?: unknown;
        builtins?: Readonly<Record<string, string>>;
    }): Promise<string>;
    /** What an intent for this ledger names, by the binding in force. */
    get ref(): LedgerRef;
    /** The program config a binding signs; `logId` defaults to the page log's id. */
    config(overrides?: Partial<Omit<LedgerProgramConfig, 'format' | 'crl'>>): LedgerProgramConfig;
    /**
     * Bind the ledger program (initial state from `genesis`) and the effects program, and seal the
     * second. An authority act: the caller needs `bind` (owner or admin). Where the log names voters
     * (`LedgerLogOptions.voters`) the same act hands it to them, and it is the last the owner does alone.
     */
    bind(genesis: LedgerGenesis, options?: {
        config?: LedgerProgramConfig;
        destinations?: readonly string[];
    }): Promise<void>;
    /**
     * Propose acts that need the voters (`VOTERS`), as one of them: they apply together, once more than
     * two thirds agree. Returns what `endorse` takes. Acts that leave a vault only to close
     * (`strandsVault`) are refused unless the caller says it knows (`closesVault`).
     */
    propose(assertions: readonly AuthorityAssertion[], options?: {
        readonly forMs?: number;
        readonly closesVault?: true;
    }): Promise<string>;
    /**
     * The ledger whose vaults check this one, when these acts change the rules they know it by; null when
     * they do not. No later state could stand there, so a vault only closes, by the last that did (Spec 07
     * §8). Whether there is a vault yet cannot be seen from here: that its config allows for one is enough.
     */
    strandsVault(acts: readonly AuthorityAssertion[]): {
        readonly logId: string;
        readonly domainId: string;
    } | null;
    /**
     * Agree to a proposal, as one of the voters. The one that completes the number puts it into force.
     * Like `propose`, it refuses what leaves a vault only to close, unless the caller says it knows.
     */
    endorse(proposalId: string, options?: {
        readonly closesVault?: true;
    }): Promise<void>;
    private requireNoVaultCloses;
    /**
     * Write one transition. The fact applies provisionally at once. For each guarded object it consumes,
     * the same fact releases the effect the transition writes (the author reads them from a simulation;
     * the effects program refuses a release whose intention or digest does not match, which refuses the
     * whole fact). `commandId` makes the request retryable and names its effect ids.
     */
    submit(transition: LedgerTransition, options: {
        commandId: string;
        authorTimeMs?: number;
        destination?: string;
    }): Promise<SubmitResult>;
    /** The effect intentions `transition` wrote into `state`, read from this replica's CAS. */
    private intentionsOf;
    /** The tables of a ledger state whose content is in this replica's memory, such as one it just exported or folded. */
    tables(state: LedgerStateJson): LedgerState;
    /** An effect intention this replica has folded (provisional), or null. */
    intention(effectId: string): Promise<EffectIntention | null>;
    /** The ledger topic as this replica has folded it (provisional). */
    read(): Promise<LedgerStateJson>;
    /** The ledger's live objects, or those that match `filter`, as this replica has folded them (provisional), by id. */
    objects(filter?: ObjectFilter): Promise<VersionedObject[]>;
    /**
     * The allowances over what a principal, or an object's account, owns, and the powers to act for it,
     * with what is left of each (provisional). `ended` ones, which were revoked or came from one that
     * was, are of no use to anyone but still exist.
     */
    allowances(grantor: Uint8Array): Promise<Allowance[]>;
    /** Every resource defined here, and how much of it there is (provisional). */
    assets(): Promise<Asset[]>;
    /** `state` with only the entries `wanted` (`readEntries`), all in memory. */
    private part;
    /** A live object by id (hex), or null. */
    object(objectId: string): Promise<VersionedObject | null>;
    /** A principal's balances as this replica has folded them (provisional), by resource id. Ids are hex. */
    balances(principalId: string): Promise<Map<string, bigint>>;
    /** What is left of a capability this replica has folded (provisional), by its object id (hex), or null. */
    grant(objectId: string): Promise<GrantRecord | null>;
    /**
     * The ledger topic at the domain's final cut, or `pending`. A final read checks the registration in
     * force at that cut too: a cut before the ledger was registered is not final for this replica
     * (`pending`, reason `unregistered-at-cut`), and nothing is while the history is disputed (`dispute`).
     */
    readFinal(): Promise<Awaited<ReturnType<LogSession['queryFinal']>> | {
        readonly kind: 'pending';
        readonly reason: 'unregistered-at-cut' | 'disputed';
    }>;
    /** A fact's standing; a decision at a final cut from before the registration, or a disputed one, is only `provisional`. */
    status(factId: string): ReturnType<LogSession['factStatus']>;
    /**
     * Whether the committee certified another history than the one this replica settled, or null (as
     * always while members with less than a third of the weight lie). An app tells its person: what
     * `facts` names was shown as final and is not. While there is a dispute nothing new turns final here.
     */
    dispute(): Dispute | null;
    /**
     * Whether the domain's final cut is one this replica follows: `requireRegistered` now, then the
     * registration in force at the cut. Another interpreter in force there throws; none makes the cut
     * not final here (false). On the `settled-sequence` lane what is settled folds under the authority
     * its last batch names, which can be later than the time before which nothing more can enter.
     */
    private registeredAtFinalCut;
    /**
     * A ledger fact's outcome on this replica now: `accepted` or the refusal code, final once
     * `status(factId)` is `final`; until then an earlier-authored fact arriving later can change it, or
     * on the `settled-sequence` lane a batch that settles others before it.
     */
    outcome(factId: string): {
        readonly outcome: string;
        readonly detail?: string;
    } | undefined;
    refusal(factId: string): {
        readonly domain: string;
        readonly code: string;
        readonly reason?: string;
    } | undefined;
    /**
     * An effect's release once it is final, else null. Chronolog verifies it against this replica's own
     * final prefix (`isVerifiedEffectRelease`), so whoever delivers the effect can demand one.
     */
    finalRelease(effectId: string): Promise<VerifiedEffectRelease | null>;
    provisionalRelease(effectId: string): Promise<unknown>;
    /** Chronolog's checkpoint of the ledger domain (`chronolog-checkpoint/v4`). */
    exportCheckpoint(): Promise<import("@chronolog/peer-session").LogCheckpointBundle | null>;
}
/** Put what every replica needs to fold the ledger into `cas`. */
export declare function putContent(cas: ContentAddressedStore, content: LedgerContent): Promise<{
    program: string;
    interpreter: string;
}>;
