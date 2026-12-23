# 02 — Temporal Semantics

**Status:** Active foundational specification (Pass 4, 2026-12-14).
**Upstream baseline:** [00 — Chronolog Integration](00-CHRONOLOG-REFACTORS.md): sovereign domains on Chronolog 0.3.3.
**Companion specifications:** [01 — Computation and Evidence](01-COMPUTATION-AND-EVIDENCE.md) · [03 — Resources and Authority](03-RESOURCES-AND-AUTHORITY.md) · [05 — Authenticated State and Witnesses](05-AUTHENTICATED-STATE-AND-WITNESSES.md) · [06 — Composition and Minimal Core](06-COMPOSITION-AND-MINIMAL-CORE.md)
**Upstream references:** `peer-session/src/log-anchors.ts` (`AnchorStatement`, `AnchorBook`, `decideDomain`) · `peer-session/src/log-entries.ts` (`compareAuthored`) · `peer-session/src/log-session.ts` (`queryFinal`, `factStatus`, `refusalOf`, `interruptedFolds`) · `peer-session/src/log-session-checkpoint-format.ts` (`chronolog-checkpoint/v4`) · `kernel/src/domain-fold.ts` (`FoldInterruptedError`, `ProgramRejectedError`)

> **Ownership ([Spec 00 §2.1](00-CHRONOLOG-REFACTORS.md)):** this document owns `CommittedDependencyLinks`, `CommittedAuthorityLink`, `FinalCutAuthorityLink`, `InputFrontier` (`ProvisionalOverlayInput`, `FinalCutInput`), `ExecutionFrontier`, `InputCertification`, `ExecutionCertification`, `InputAncestryProof`, `CertifiedFrontier` and `DomainOrderingMode` (all in `packages/core/src/types.ts`), states what the ledger reducer receives per fact, and states how the ledger uses the ordering lanes of a domain declaration. Specs 01, 03, 05 and 06 import these definitions.
>
> **Codec ([Spec 00 §2.2–§2.3](00-CHRONOLOG-REFACTORS.md)):** every canonical structure below is encoded with `encodeLedgerCbor` and hashed with the registered `hashDomain` keys. Wire tags freeze only after the independent Lean 4 and TypeScript evaluators pass the golden conformance vectors ([Spec 06 §5](06-COMPOSITION-AND-MINIMAL-CORE.md)).

---

## 0. Scope

Distributed applications go wrong when they conflate different notions of time:

1. **Receipt time used as order.** Two replicas that received facts in different orders disagree on the result.
2. **An unbounded client clock drives deadlines.** An author backdates a release past an escrow expiry.
3. **Conflated frontiers.** Mixing the input cut with execution output, hashing local diagnostics, or omitting a lagging execution certificate's own input cut gives replicas incompatible commitments.
4. **Local effect dispatch decides validity.** Two replicas with the same facts but different local webhook histories disagree on what is final.

A domain folds in one of two orders ([§3](#3-ordering-lanes)): by its facts' own times `(authorTime, factId)`, final by Chronolog's anchors (`decideDomain`, [Spec 00 §3.3](00-CHRONOLOG-REFACTORS.md)), or as its members agreed, final by their batch certificates ([Spec 00 §3.4](00-CHRONOLOG-REFACTORS.md)). There is no receipt-time order. The ledger has no fold engine of its own: Chronolog's fold runs each domain's pinned reducer, and results are authoritative through `queryFinal` and `factStatus` ([Spec 00 §3.2](00-CHRONOLOG-REFACTORS.md)).

This specification defines six temporal facts, what the ledger reducer receives per fact, the frontier and certification types the evidence framework uses, the ordering lanes as the ledger uses them, domain isolation, and the checkpoint and device-fault rules.

---

## 1. Six Distinct Temporal Facts

| # | Temporal fact | Canonical field(s) | Producer | Trust and meaning |
|---|---|---|---|---|
| **1** | **Authored time** | `authorTime` (`U64`); the reducer sees it as `tx.authorTimestampMs` | Fact author | Signed wall-clock time. Untrusted on its own. Once the fact is final, anchor finality bounds it to within `slackMs` of when the signers listed it. With `DomainPrivacy.authorTime = 'sealed'` it travels inside the envelope: blind signers list the envelope with no time, and readers decide with the real time. |
| **2** | **Receipt time** | `receivedAtMs` (`U64`) | Receiving replica or relay | Observation time at one host. Not canonical across peers, never part of order or finality, never turned into a final cut. |
| **3** | **Final position** | Position in authored order `(authorTime, factId)` at or below the domain's final cut `finalThroughMs` (`LogSession.finality(domain)`, the cut of a `queryFinal` result); on the `settled-sequence` lane, batch height and place in the batch | The domain's finality verifier: `anchor-quorum` through `decideDomain`, or a chain of batch certificates | Fixes which inputs are final and their order. Says nothing about execution or validity. |
| **4** | **Execution position** | Index of the fact in the domain's fold | Chronolog's fold | Equals the final position for final facts. Above the cut it can shift when a fact with an earlier `authorTime` arrives or, on the `settled-sequence` lane, when a batch settles others first. |
| **5** | **Effective application time** | `effectiveTimeMs` (`BatchContext.effectiveTimeMs`) / SQL `op_time()` (`U64`) | The fold | `effectiveTimeMs = authorTime`. The only clock reducers, CRL predicates and SQL (`datetime('now')`, `op_time()`) see, so all replicas compute the same deadlines, expiries and timelocks. |
| **6** | **Stability** | `VerifiedClaim.verifiedOrdering.stability` (`provisional \| membership \| prefix`) and `faultModel` | A verifier evaluating a `ClaimBundle` against an `AcceptancePolicy` ([Spec 01](01-COMPUTATION-AND-EVIDENCE.md)) | Not a timestamp and not a 1D finality rank. Says whether a fact's membership or executed meaning can still change. |

### 1.1 Separation rules

1. **Receipt time is never order or finality.** A receipt timestamp or arrival cursor is never part of an `InputFrontier` and is never made into a final cut.
2. **Only the finality verifier refuses a late fact.** A fact leaves the final prefix only when the verifier refuses it. That is `late`: authored more than `slackMs` before enough signers listed it, or, on the `settled-sequence` lane, more than the window before a batch that left it out. The fold never drops a final fact because of its `authorTime`, and a refusal never changes once decided.
3. **One time decides what has begun or run out, and it never goes back.** `effectiveTimeMs` is given to the rules by whoever runs them, and is never a field of a transaction. On the `settled-sequence` lane it is the one `now` of the batch, so an old date brings nothing back that has run out. In timestamp order it is the fact's own signed time. A fact authored more than `slackMs` before the signers list it is refused as `late` there, and one dated more than `maxFutureSkewMs` ahead is held. So its author can shift it by at most `slackMs`, and contracts choose escrow expiries, auction closes and timelocks with that margin. That a payment ran out is certain once a closing at or after its `validUntil` is final and the payment is not before it.
4. **Only the final cut closes authored time.** Seeing or receiving facts closes nothing. Authored time is closed through `finalThroughMs` once the verifier decides every fact up to it (§3.1). With finality `none` nothing is ever closed.
5. **Input finality never implies execution validity.** A final fact may fold to a deterministic rejection or fuel exhaustion without changing its final position.
6. **Local effect dispatch never decides validity.** Effects are the closed `chronolog/effects` program, released at finality by `createSessionEffects`. Whether a replica has delivered an effect is local state for idempotency and uncertain-outcome handling. It never affects an anchor decision, a verifier decision or a fold.
7. **Stability is never inferred from elapsed time.** Time passing does not raise `'provisional'` to `'prefix'` without verified evidence ([Spec 01](01-COMPUTATION-AND-EVIDENCE.md)).

---

## 2. Reducer Input and the Three Frontiers

### 2.0 Shared types and what the reducer receives per fact

```ts
/** 32-byte digest, CBOR bstr(32). */
export type Digest32 = Uint8Array

/** SHA-256("chronolog/principal/v1" || mldsa65PubKey[1952]). */
export type PrincipalId = Digest32

/** Unsigned 64-bit integer (0n .. 2n**64n - 1n); never coerced to a JS number by decoders. */
export type U64 = bigint
```

The ledger is one pinned program on its domain's `ledger` topic (`packages/ledger-program/src/reducer.ts`). Chronolog orders the domain's facts and calls `reduce(state, tx, ctx)` once for each `transition` part, in the domain's order:

* `state`: the ledger topic's `LedgerStateJson` (`state.ts`): the root of the ledger's tables tree and the genesis entries not yet in it (`pending`, initial state only) ([Spec 05 §2.1](05-AUTHENTICATED-STATE-AND-WITNESSES.md)).
* `tx`: `{ intent, payload, factId, authorTimestampMs }`. `intent` is the command name (only `transition` is known; any other is refused `ledger:unknown_command`). `payload` is a `TransitionPayload`: the hex-CBOR `TransitionIntent`, the signers' ML-DSA-65 keys, and optionally signed agreements and the programs of non-built-in predicates. An undecodable payload is refused `codec:invalid_cbor`.
* `ctx`: `{ config, effectId(slot) }`. `config` is the binding's signed `LedgerProgramConfig` (`format`, `crl`, `predicates`, `logId`, `domainId`, `authorityCutMs`, `maxFuel`, `revokedPrincipals`, `roles`, `programs`, `sources`). An invalid config throws; it is never a refusal.

From these the reducer builds the kernel's `BatchContext` (`kernel.ts`): `factId`, `effectiveTimeMs = authorTimestampMs`, `remainingStatementFuel = config.maxFuel`, `authority = { authorityCutMs, keys, revokedPrincipals, caps, programs, sources }` (keys from the payload, everything else from the config), the payload's signed statements and imports, `effectId`, the host's signature verifier, and the pinned interpreter when `config.predicates = 'wasm'`. The context has no height or batch index: a fact's position is not told to it. The kernel reads and writes the ledger tables through the `chronolog:prolly` builtin, starting from the root `state` names. A refused transition returns `{ ok: false, code }` and leaves the state as it was; Chronolog records the refusal.

The reducer runs the same way for provisional and final facts. It sees no final cut, anchor statement, authority-domain state or dependency cut: finality is read outside it (`factStatus`, `queryFinal`), and its authority is the binding config, which changes only by a rebind (a Chronolog authority act). Rules:

1. **Per-fact folding.** Facts are folded one at a time in the domain's order, as Chronolog's fold does. A batch is an order and not a transaction. The ledger domain's record gives each fact 5,000,000 fuel (`LEDGER_FACT_FUEL`); the binding's `maxFuel` bounds CRL statement fuel inside it. The conformance suites pin what the tables and the predicates of an escrow cost of it. A multi-resource transaction is one fact with several parts ([Spec 03](03-RESOURCES-AND-AUTHORITY.md)), so its atomicity comes from the fact: an `effects` release is a second part of the same fact.
2. **Authored clock.** `effectiveTimeMs = tx.authorTimestampMs`, bounded as §1.1 rule 3 says.

### 2.1 The three frontiers

The page-log flow builds none of the frontier types below. They exist in `packages/core` for the evidence framework: `ClaimBundle.coverage` and `.execution` ([Spec 01](01-COMPUTATION-AND-EVIDENCE.md)), the certified-export verifier `verifyCertifiedExport` (evidence for a reader outside the log), and golden vector GV-18. In every frontier, `domainStateRoot` is the ledger state commitment: the root of the ledger's tables tree ([Spec 05 §2.3](05-AUTHENTICATED-STATE-AND-WITNESSES.md)). The page-log validity-proof binding (`ledgerStepBinding`, `packages/runtime/src/proof-backend.ts`) uses its own input hash, `prefixedHash('chronolog-ledger/step-input/v2', encodeLedgerCbor([cut, factId, txId, preStateDigest]))`, and an `ExecutionFrontier` whose `domainStateRoot` is the statement's `postStateDigest`, the post-state tables root.

Each domain `d` has three frontiers that advance independently:

```mermaid
flowchart LR
    CL["Chronolog page log<br/>(an order and its finality, §3)"] --> IF["1. InputFrontier(d)<br/>input cut<br/>(no execution claim)"]
    IF -->|"Chronolog's fold<br/>(pinned programs)"| EF["2. ExecutionFrontier(d)<br/>[inputFrontierHash, domainStateRoot, statementFuelUsed]<br/>(no local diagnostics)"]
    IF -->|"bft-qc commit QC"| CF["3. CertifiedFrontier(d)<br/>portable evidence<br/>(lagging execution binds its own InputFrontier)"]
    EF -->|"replay / execution QC /<br/>registered proof verifier"| CF
    CF --> CB["ClaimBundle -&gt; VerifiedClaim -&gt; AcceptancePolicy"]
```

### 2.2 `InputFrontier`

`InputFrontier` is a tagged union. It commits to the input cut of domain `d`, its authority link, its dependency cut, and whether the environment is closed. Provisional state has its own variant; there is no `-1` sentinel. A page log produces one settled input: the final cut, carried as Chronolog's finality certificate.

```ts
/** Read-only cross-domain and foreign dependencies of an input cut, pinned by digest. */
export interface CommittedDependencyLinks {
  readonly localViews?: Readonly<Record<string, { readonly throughMs: U64; readonly viewRoot: Digest32 }>>
  readonly foreignImports?: Readonly<Record<string, {
    readonly logId: Digest32
    readonly domainId: string
    readonly finalThroughMs: U64
    readonly statementHash: Digest32
    readonly domainStateRoot: Digest32
  }>>
}

/** A provisional overlay's link to the authority domain at its final cut. */
export interface CommittedAuthorityLink {
  /** The authority domain's final cut (author-time ms). */
  readonly authorityCutMs: U64
  readonly authorityStatementHash: Digest32
  readonly authorityRoot: Digest32
}

/** A final cut's link: the authority domain's final cut it is authorized against, and the authority state there.
 *  The authority statement is not stored: it is `certificate.authority`. */
export interface FinalCutAuthorityLink {
  readonly authorityCutMs: U64
  readonly authorityRoot: Digest32
}

/** Variant 1: local provisional overlay. */
export interface ProvisionalOverlayInput {
  readonly kind: 'provisional-overlay'
  readonly logId: Digest32
  readonly domainId: string
  readonly orderingMode: 'authored-crdt' | 'settled-sequence'
  /** Hash of the InputFrontier this overlay extends, or null. */
  readonly baseFrontierHash: Digest32 | null
  readonly inputCommitment: Digest32
  /** Signed facts covered through this frontier, rejected facts included. */
  readonly factCount: U64
  readonly authorityLink: CommittedAuthorityLink
  readonly dependencies: CommittedDependencyLinks
  /** True iff the domain forbids ambient reads outside declared dependencies. */
  readonly closedEnvironment: boolean
}

/** Variant 2: a domain's final cut, as Chronolog's finality certificate states it. */
export interface FinalCutInput {
  readonly kind: 'final-cut'
  readonly logId: Digest32
  readonly domainId: string
  readonly orderingMode: 'authored-crdt' | 'settled-sequence'
  readonly contractHash: Digest32 | null
  /** `chronolog-finality-certificate/v2`, validated by Chronolog's codec. */
  readonly certificate: FinalityCertificate
  /** `settled-sequence` only: the last settled batch's `atMs`, the cut's time. */
  readonly settledAtMs?: U64
  readonly authorityLink: FinalCutAuthorityLink
  readonly dependencies: CommittedDependencyLinks
  readonly closedEnvironment: boolean
}

export type InputFrontier = ProvisionalOverlayInput | FinalCutInput

export type DomainOrderingMode = 'authored-crdt' | 'settled-sequence'
```

`orderingMode` uses `DomainOrderingMode` names. The domain declaration names lanes with `OrderingLane` (`'authored-order' | 'settled-sequence'`, `packages/core/src/domains.ts`; [Spec 00 §3.1](00-CHRONOLOG-REFACTORS.md)): `'authored-crdt'` is the frontier name for the `'authored-order'` lane.

**The finality certificate.** `FinalityCertificate` (`chronolog-finality-certificate/v2`, from `@chronolog/peer-session`) carries the genesis, the domain, the authority domain's certificate ref (`authority`, null only for the authority domain itself), the cut, the binding segments, evidence refs, the held facts (a prolly map), `start` (null from the genesis), `decided.accepted` and `decided.refused` (prolly sets of fact ids, with counts) and `end.verifierStateRoot`. `finalCutOf` (`packages/core/src/final-cut.ts`) derives every other value of the final cut from the certificate; none is stored in the input:

| `FinalCut` field | Source |
|---|---|
| `finalThroughMs` | `certificate.cut.finalThroughMs`; on the `settled-sequence` lane the input's `settledAtMs` |
| `inputCommitment` | the 32 bytes of `certificate.decided.accepted` |
| `factCount` | `certificate.decided.count.accepted` |
| `statementHash` | `finalityCertificateRef(certificate)` as 32 bytes (`certificateRefBytes`) |
| `predecessorHash` | `certificate.start.verifierStateRoot` as 32 bytes, or null when `start` is null |
| `authorityStatementHash` | `certificate.authority` as 32 bytes, or null for the authority domain's own certificate |

A `settled-sequence` certificate's cut is a height and a head. Its time stands only in the certificate's evidence, so the input says it as `settledAtMs`, and `verifyFinalCuts` reads the batch and gives the time it has. An input whose `orderingMode` is not its certificate's lane, or that has a `settledAtMs` where none belongs or lacks it, throws `TypeError('final-cut:lane')`.

`authorityLink` is not derived: it carries `authorityCutMs` and `authorityRoot`. `verifyFinalCuts(inputs, cas)` runs `verifyFinalityCertificate` on each input's certificate over the CAS and returns, by certificate ref, the log id its genesis names, the domain, the verdict, the cut's time and the authority certificate's cut. `verifyCertifiedExport` refuses a final cut whose certificate is not in that result with the same `logId`, `domainId`, time and `authorityCutMs` (`export:invalid_claim_bundle`); for the authority domain's own certificate the authority cut is its own cut. Nothing checks `authorityRoot` against authority state (§4.2).

**`inputFrontierHash`.** `hashDomain('inputFrontier', encodeLedgerCbor(encodeInputFrontier(f)))`, tag `chronolog/input-frontier/v1` (`types.ts`). A `provisional-overlay` input encodes as the map of its fields. A `final-cut` input encodes as a 9-element array:

| # | Element | CBOR |
|---|---|---|
| 1 | `'final-cut'` | text |
| 2 | `logId` | bstr(32) |
| 3 | `domainId` | text |
| 4 | `orderingMode` | text |
| 5 | `contractHash` | bstr(32) or null |
| 6 | certificate ref: `certificateRefBytes(certificate)` | bstr(32) |
| 7 | `{ authorityCutMs, authorityRoot }` | map: uint, bstr(32) |
| 8 | `dependencies` | map; `localViews` and `foreignImports` appear only when present, so `{}` is the empty map |
| 9 | `closedEnvironment` | bool |

The certificate enters the hash only through its ref, so Lean treats the ref as an opaque 32-byte input and never encodes a certificate. The input carries no predecessor, commitment or count. `settledAtMs` is not among these elements: the ref already fixes the batch, and an input that says another time is refused. A bft-qc `CommitSignable` over a final cut takes `finalThroughMs`, `statementHash` and `predecessorHash` from `finalCutOf` (`verifyInputQC`, `evidence.ts`), with `inputFrontierHash` as above; an input with a null `contractHash` has no commit QC (`qc:context_mismatch`).

### 2.3 `ExecutionFrontier`

`ExecutionFrontier` is a 3-element array: the input cut, the resulting ledger state commitment, and the fold's fuel count. `domainStateRoot` is the root of the ledger's tables tree after the fold, the 32 bytes of its root header's CAS hash ([Spec 05 §2.3](05-AUTHENTICATED-STATE-AND-WITNESSES.md)). There is no domain header: Chronolog's checkpoint `stateRoot` commits the ledger topic's JSON, which names the tables root.

```ts
/** [inputFrontierHash, domainStateRoot, statementFuelUsed]. No local diagnostics. */
export interface ExecutionFrontier {
  readonly inputFrontierHash: Digest32
  readonly domainStateRoot: Digest32
  readonly statementFuelUsed: U64
}
```

```text
executionFrontierHash = hashDomain('executionFrontier', encodeLedgerCbor(encodeExecutionFrontier(executionFrontier)))   // tag chronolog/execution-frontier/v1
```

**No local diagnostics.** Outcome logs, UI traces and local outcome indices are stored outside the tables tree and `ExecutionFrontier`. Two implementations that compute the same state produce the same `domainStateRoot` and `executionFrontierHash` whether or not they kept diagnostics.

**Determinism.** Given the same facts in the same order, the same pinned programs and the same binding config, every Tier-1 runtime computes the same tables root, or Chronolog interrupts the fold on a device fault and computes it once the fault clears (§5.2).

### 2.4 `CertifiedFrontier`

`CertifiedFrontier` carries portable evidence for an `InputFrontier`, an `ExecutionFrontier`, or both. A `CertifiedFrontier` that carries an execution frontier also carries that execution's own input frontier, with `inputFrontierHash(executedInputFrontier) === executionFrontier.inputFrontierHash`. If a newer input cut accompanies a lagging execution, `tipAncestry` links the two.

```ts
export type InputCertification =
  | { readonly kind: 'none' }
  /** bft-qc evidence: a weighted committee's commit QC over a FinalCutInput's certificate (`verifyInputQC`, Spec 06 §2). */
  | { readonly kind: 'committee-quorum'; readonly statementCbor: Uint8Array; readonly quorumCertCbor: Uint8Array }

export type ExecutionCertification =
  | { readonly kind: 'none' }
  | { readonly kind: 'local-replay'; readonly verifiedAtMs: U64 }
  /** bft-qc evidence: the committee's execution QC over `executionFrontierHash` (Spec 06 §2). */
  | { readonly kind: 'committee-exec-cert'; readonly executedThroughMs: U64; readonly quorumCertCbor: Uint8Array }
  /** A proof from a backend in the proof-verifier registry (Spec 00 §3.1). */
  | {
      readonly kind: 'validity-proof'
      readonly backendId: string
      readonly relationId: Digest32
      readonly verifierDigest: Digest32
      readonly imageDigest: Digest32
      readonly receiptCbor: Uint8Array
    }

/** Links a lagging executed cut to a newer input cut of the same domain. */
export interface InputAncestryProof {
  readonly fromInputFrontierHash: Digest32
  readonly toInputFrontierHash: Digest32
  readonly headerChainCbor: readonly Uint8Array[]
}

export interface CertifiedFrontier {
  /** The InputFrontier `inputCert` authenticates (the latest known cut if execution lags). */
  readonly inputFrontier: InputFrontier
  readonly inputCert: InputCertification
  readonly execution?: {
    readonly executedInputFrontier: InputFrontier
    readonly executedInputCert: InputCertification
    readonly executionFrontier: ExecutionFrontier
    readonly executionCert: ExecutionCertification
    /** Required whenever `executedInputFrontier` differs from `inputFrontier`. */
    readonly tipAncestry?: InputAncestryProof
  }
}
```

A finality certificate is the input evidence of a `FinalCutInput`. A `committee-quorum` QC is an evidence item about that certificate, not a second cut: its `CommitSignable.finalThroughMs`, `statementHash` and `predecessorHash` are the certificate's (§2.2). `verifyCertifiedExport` (`packages/core/src/evidence.ts`) checks a `CertifiedFrontier` whose coverage is a `FinalCutInput`: both the executed input and the tip must be final cuts whose certificates are in `env.finalCuts` (§2.2) and carry a commit QC. When the tip differs from the executed cut it requires a later tip `finalThroughMs`, a `tipAncestry` whose hashes name both frontiers, and the caller's `env.verifyAncestry`; the verifier does not read `headerChainCbor` itself.

### 2.5 Frontiers advance at different rates

1. **Input ahead of execution.** A replica can know a domain's final cut `T_in` while its fold is stopped at `T_exec < T_in` by a device fault (§5.2). Evidence for that state carries `inputFrontier` at `T_in`, `execution.executedInputFrontier` at `T_exec`, an `executionFrontier` bound to that input, and `tipAncestry` from `T_exec` to `T_in`.
2. **Checkpoints and proofs lag live folding.** A domain may fold continuously, publish a checkpoint every so often, and attach validity proofs from a registered backend later still. Each verifier evaluates the resulting `VerifiedClaim` against its own `AcceptancePolicy` ([Spec 01](01-COMPUTATION-AND-EVIDENCE.md)).

---

## 3. Ordering Lanes

A domain's lane comes from its declaration ([Spec 00 §3.1](00-CHRONOLOG-REFACTORS.md)): `'authored-order'` or `'settled-sequence'`. A ledger can be on either; the presets that choose, and what each guarantees, are in [Spec 00 §3.4](00-CHRONOLOG-REFACTORS.md).

### 3.1 `'authored-order'`

Collaborative documents, notes and chat use this lane, the authority domain always does, and a ledger may.

* **Sort key** (Chronolog's `compareAuthored`): `orderKey(fact) = (fact.authorTime, factId)`, where `factId = SHA-256(payload ‖ signature)`. The author plays no part. Lean's `authoredOrder` (`formal/lean/ChronologLedger/Frontiers.lean`) uses this key.
* **Late-arriving facts.** When a fact arrives that sorts before already-folded facts above the final cut, the fold re-runs only the provisional suffix after it. The final prefix is never re-run. A fact authored at or before the cut that the signers did not list in time is refused with code `late` (`refusalOf(factId)`).
* **Closure.** Seeing or receiving facts closes nothing, because an offline device can still submit a valid fact with an earlier `authorTime`. Receipt alone never gives `'prefix'` stability. Under anchor finality a signer votes `accept` on a fact if it listed it no later than its first statement dated at or after `authorTime + slackMs`, and `veto` if that statement exists without the listing. On main a fact is accepted once `q` signers accept and refused (`late`) once `n − q + 1` veto, and decisions never change. The final cut `finalThroughMs` stops before the first undecided fact. On main it can move back: a listing of a fact the replica does not hold blocks the cut until the fact is fetched, even when the fact is already refused (§6.2). The ledger does not ratchet the cut itself; `readFinal` returns whatever `queryFinal` reports. With finality `none` nothing closes and the domain stays provisional.
* **Stability ceiling:**
  * `'provisional'` if the fact is not final, the finality is `none`, or `authorTime > finalThroughMs`;
  * `'membership'` if it is accepted at or below `finalThroughMs` while execution is unverified or `closedEnvironment` dependencies are not final;
  * `'prefix'` only once it is accepted at or below `finalThroughMs`, its computation is verified, and every required `closedEnvironment` dependency is final and verified.
* **Economic domains.** A ledger result counts once it is final: `queryFinal` returns `{kind: 'final', ...}` or `factStatus` reports the fact final. A replica runs the same facts provisionally, so a user sees a transfer or escrow step at once; finality confirms or refuses it later, and nothing in a normal path waits. With finality `none` no settlement is possible, and no other ledger can import from the domain. The ledger's authority is the binding config (§2.0); Chronolog's authority domain decides who may rebind it.

### 3.2 `'settled-sequence'`

Here the order comes from evidence: batches of fact ids, one a height, each naming the one before it by digest and certified by the domain's orderer or committee. The settled prefix is batches `1..H` one after another. Nothing in it is reordered or dropped.

* **Above it**, local and received writes apply at once as a provisional tail in authored order. A batch that settles others first can change what they come to, as with two spends of one balance: every replica then has the same one accepted and the other refused, whichever it had shown.
* **Late facts.** A fact dated more than `windowMs` before a batch that left it out is refused (`late`). One dated later than that is simply settled by the next batch, after what is already there.
* **Under the authority of its time.** A batch names the authority domain's final cut it was made under, and holds only facts dated at or before it.
* **Stability** is as in §3.1, with "in a settled batch" for "at or below `finalThroughMs`".
* **Two histories** can only come from a third or more of the committee's weight lying. A replica that sees both stops settling and says so (`waiting: {kind: 'conflict'}`, `LedgerSession.dispute`, [Spec 00 §3.4](00-CHRONOLOG-REFACTORS.md)).

### 3.3 Lane comparison

| Property | `'authored-order'` | `'settled-sequence'` |
|---|---|---|
| **Order** | `(authorTime, factId)` | batch order through height `H`, then the authored-order tail |
| **Finality** | final cut `finalThroughMs` from `decideDomain` | settled height `H` from the bound verifier |
| **Late-authored offline fact** | shown at once; refused (`late`) if not listed within `slackMs`, otherwise folded at its authored position | refused (`late`) outside the batch-time window |
| **`effectiveTimeMs`** | `authorTime`, bounded by `slackMs` | `authorTime`, bounded by the window |
| **Re-runs final facts?** | never; provisional suffix only | never; provisional tail only |
| **A payment is final** | once the slack has passed, and every fact before it is decided | with the batch it is in, about the authority domain's `slackMs` later |
| **Workloads** | collaboration, authority, ledgers of people who know each other | ledgers where many pay at once, and L2s |

---

## 4. Domain Isolation and Authority

### 4.1 Domain as the execution and commitment boundary

1. **Disjoint folds.** Every domain of a page log (the authority domain, a document domain such as `collab`, the ledger domain, or an encrypted key-group domain) has its own fold and its own final cut.
2. **Single-domain writes.** A fact writes topics of one domain; Chronolog refuses one whose parts touch topics of more than one domain (`CROSS_DOMAIN_WRITE`).
3. **Read isolation.** A non-default domain reads only its own topics; an ambient read of another domain raises Chronolog's `FlowRuleViolationError`. Cross-domain reliance is explicit and pinned by digest inside the fact payload (for example an agreement's digest, §4.3).

### 4.2 Authority

On a page log the ledger's authority is the binding's signed `LedgerProgramConfig` (§2.0):

1. **Pinned authority cut.** An intent names `authorityCutMs`, the authority domain's final cut it is authorized against; the kernel refuses it unless it equals the config's `authorityCutMs` (`auth:authority_cut_mismatch`). A signed agreement's `authorityCutMs` is checked the same way. A rebind raises the cut.
2. **Keys prove themselves.** A signer's principal id is the hash of the ML-DSA-65 key the payload carries, so no key directory is read.
3. **Revoked principals** come from the config's `revokedPrincipals`. **Roles** come from the log's authority at the fact's authored time, for the role names the config lists ([Spec 03 §1.2](03-RESOURCES-AND-AUTHORITY.md)). Capabilities are revoked by transitions and recorded in the ledger's `grants` table ([Spec 03 §1.5](03-RESOURCES-AND-AUTHORITY.md)).
4. **No retroactive change.** A rebind is a later fact. Chronolog never re-runs the final prefix, so a final fact keeps the outcome it had under the config it was folded with.

Authority links (`FinalCutAuthorityLink` on a final cut, `CommittedAuthorityLink` on a provisional overlay, §2.2) appear only in evidence. The integrity check refuses a claim whose subject and coverage name a different `authorityCutMs` or `authorityRoot` (`AUTHORITY_CUT_MISMATCH`); `verifyCertifiedExport` refuses a final cut whose `authorityCutMs` is not its authority certificate's cut, and a subject whose `authorityRoot` differs from a recognized log's `pinnedAuthorityRoot` (`export:invalid_claim_bundle`). Nothing checks `authorityRoot` against the authority domain's state: that needs the shared authority model and domain declarations on the authority domain, both TODO(upstream) ([Spec 00 §5](00-CHRONOLOG-REFACTORS.md), [Spec 03](03-RESOURCES-AND-AUTHORITY.md)).

### 4.3 Collaborative and economic domains together (document-digest invariance)

The Minimal Core demonstration ([Spec 06 §3](06-COMPOSITION-AND-MINIMAL-CORE.md), `examples/escrow-demo`): Alice and Bob draft a purchase agreement, sign the exact agreement terms, fund an escrow bound to them, and keep editing the draft.

```text
Page log L
 ├── domain "authority"  (Chronolog's: roles, binds, seals)
 │
 ├── domain "collab"     (authored-order, edits shown at once; final under the owners' anchors)
 │     └── doc_v1 (documentDigest D1) ──[later edit]──► doc_v2 (D2)
 │
 └── domain "escrow"     (authored-order here, the ledger and effects topics; final under the owners' anchors)
       └── escrow E locked under a signed agreement statement -> digest = A1
           (binding documentDigest D1, documentRef, participants, terms, target log/domain)
           the ledger topic state is unchanged by collab edits
```

**Invariance rule:**

1. A transition in the ledger domain never takes a live read dependency on a `collab` topic.
2. To bind an economic transition to collaborative content without claiming prefix stability for a revisable document, the locking transition names a signed statement (Spec 03 §2.1), the escrow agreement. It binds the immutable `documentDigest` of `doc_v1`, the participants, the target `(logId, domainId)`, the asset, the terms and the authority cut (`authorityCutMs`).
3. Any later or late-arriving edit in `collab`, even one backdated before the escrow's funding, changes only `collab`'s fold.
4. The ledger topic state and the escrow's check against the agreement stay bit-for-bit unchanged (`TS-05`).

---

## 5. Checkpoints and Device Faults

### 5.1 Checkpoints

**Format.** The ledger has no checkpoint format of its own. It uses Chronolog's `chronolog-checkpoint/v4` (a final fold through `throughMs`).

**One commitment chain.** A checkpoint's `stateRoot` commits the ledger topic's JSON (through its header), the JSON names the tables root, and the tables root commits every entry: checkpoint `stateRoot` → topic state → tables root → entry. A certified export can carry the checkpoint header JSON whose ledger-topic state names its tables root ([Spec 05 §2.3](05-AUTHENTICATED-STATE-AND-WITNESSES.md)).

**Flow** (`packages/runtime/src/{ledger-session,replica}.ts`). `LedgerSession.exportCheckpoint()` returns Chronolog's checkpoint bundle of the ledger domain's final fold. `installLedgerCheckpoint(source, target, signer)` has an owner or admin sign the claim over its root (`signCheckpointClaim`: `logId`, `domain`, `throughMs`, `stateRoot`), hands the target the authority domain's facts and anchors, and calls `installCheckpoints`, which verifies the claim and the signer's role at the cut. A claim signed by a writer is refused (`CHECKPOINT_CLAIMER_UNTRUSTED`). Later facts reach the new replica by `reconcilePeerSessions`; it folds only the tail. The replica needs no host. The bundle names the content its state references by root, and `installLedgerCheckpoint` copies that content once the claim is accepted, each node checked against its hash ([Spec 00 §3.2](00-CHRONOLOG-REFACTORS.md)).

**Rules the ledger relies on:**

1. **Honest classification.** In a `ClaimBundle`, an owner- or admin-signed checkpoint gives `checkpoint-trusted` computation and `continuation-complete` availability ([Spec 01](01-COMPUTATION-AND-EVIDENCE.md)). It is never promoted to `local-replay`, `committee-attested` or `validity-proven`. A higher-assurance policy asks for a validity proof from a registered backend, `bft-qc` execution evidence, or full replay. `LedgerSession` itself reports no computation class; per-domain evidence is Chronolog's `evidenceForDomain`, on application sessions.
2. **Clean tail.** Every tail fact after a checkpoint at final cut `T` has `authorTime > T`: a fact authored at or before `T` is either in the checkpointed prefix or refused (`late`).
3. **Full replay is opt-in.** Chronolog's application sessions start from an owner- or admin-claimed checkpoint by default and replay from genesis only with `checkpoints.trust = 'none'`. `LedgerSession` installs checkpoints only through `installLedgerCheckpoint`.

### 5.2 Device fault isolation

A device fault never becomes a committed rejection; otherwise replicas with different caches or networks would disagree on the ledger state. Chronolog's fold makes the split (`kernel/src/domain-fold.ts`):

* **Deterministic outcomes (committed).** The ledger reducer returns `{ ok: false, code }` for every refusal: the kernel's rejection codes ([Spec 03](03-RESOURCES-AND-AUTHORITY.md)), `codec:invalid_cbor`, `ledger:unknown_command`, `predicate:missing_program` (the fact does not carry a program its predicates name), and `predicate:fuel_exhausted`, which also covers an interpreter arena trap (`resource:arena_exhausted` in `crl-call.ts`, charged the whole fuel limit). Chronolog's own `ProgramRejectedError`, `SovereignFuelExhaustedError`, `FlowRuleViolationError` and `CROSS_DOMAIN_WRITE` are equally deterministic, as is a `late` refusal, which the anchors decide before the fold.
* **Device faults (fold interrupted, nothing committed).** Chronolog raises `FoldInterruptedError` with `reason: 'missing-content'` (a content node the fact needs is not in this replica's CAS: the program bundle, the CRL interpreter, or a node of the ledger's tables tree that a `chronolog:prolly` call visits; `missing` names it) or `reason: 'host-fault'` (any other error a program throws). The reducer throws, and never returns as a refusal, `HostFaultError` (`packages/core/src/types.ts`) for a program digest mismatch, an invalid CRL result, an unexpected interpreter response, or a failed `chronolog:wasm` call; it also throws on an invalid signed config. Chronolog's own wasm fuel and stack exhaustion (`vm:fuel_exhausted`, `vm:stack_exhausted`) are rethrown to Chronolog.
* **Resumption.** The interrupted fact has no outcome and changes no state, and nothing after it is folded; `LogSession.interruptedFolds` reports the domain. Every sync and the next open retry, and a replica that gets past the fault decides the fact as every other replica does. A replica's CAS is seeded with the program, interpreter and effects program when it opens, because the peer fact protocol carries no CAS content: TODO(upstream: peer CAS fetch over the fact protocol).

---

## 6. Formal Properties and Acceptance Tests

### 6.1 Lean 4 obligations

> **Status (2026-12-22): none of the theorems below is mechanized yet; none of the names exists in `formal/lean`.** The closest proved statement is `transition_stays_home` (`formal/lean/ChronologLedger/History.lean`): an accepted transition names the ledger it is applied to, and every object it creates belongs to that ledger. It is a special case of item 2. Spec 03 §6.3 lists the status of the resource theorems.

1. **`final_prefix_stability`** *(not yet mechanized)*
   ```lean
   theorem final_prefix_stability
     (d : Domain) (S₁ S₂ : InputPrefix) (hPrefix : S₁ ⊑ S₂)
     (hClosed : closedEnvironment d) (hValid : validChain S₂) :
     ∀ i < S₁.length,
       execFrontierAt (fold d S₂) i = execFrontierAt (fold d S₁) i
   ```
   *Appending valid final facts never changes the state after an earlier final fact or its committed receipt.*

2. **`domain_isolation_noninterference`** *(not yet mechanized; see `transition_stays_home`)*
   ```lean
   theorem domain_isolation_noninterference
     (L : Log) (collab resources : DomainId) (hNe : collab ≠ resources)
     (e : Fact) (hTarget : targetDomain e = collab) :
     executionFrontier (applyFact L e) resources = executionFrontier L resources
   ```
   *A write, a re-run of the provisional suffix or a late backdated edit in `collab` leaves the ledger domain's state and an escrow's agreement binding unchanged.*

3. **`checkpoint_continuation_equivalence`** *(not yet mechanized)*
   ```lean
   theorem checkpoint_continuation_equivalence
     (d : Domain) (P₁ P₂ : InputPrefix)
     (hPre : checkpointContinuationPrecondition d P₁ P₂) :
     fold d (restoreCheckpoint (exportCheckpoint d (fold d (genesis d) P₁))) P₂ = fold d (genesis d) (P₁ ++ P₂)
   ```
   *Restoring a verified checkpoint and folding the tail gives the same state as replaying from genesis.*


### 6.2 TLA+ models

Anchor finality itself is model-checked upstream in Chronolog's `specs/tla/AnchorFinality.tla` (unweighted signers): decisions agree across replicas and are stable at or below the cut, and accepted facts at or below the cut are held. It does not check that the cut never moves back. The ledger's models (`formal/tla`):

* **`MixedDomainIsolation.tla`** (`Edits = 3`). State: the authority cut `authorityCut` and its root, offline and folded `collab` edits, the escrow's facts `escrowFacts`, its root, agreement digest and pinned document. Actions: `AdvanceAuthority` (cut 1 to 2), `AuthorOfflineCollabEdit`, `RewindCollabOnLateEdit`, `FundEscrow`, `ReleaseEscrow`. Checked:
  * `CollabRewindZeroImpactOnResources` (temporal property): any step that changes the `collab` edits leaves the escrow's root, agreement digest, pinned document and facts unchanged.
  * `CutPinnedAuthoritySafety`: the authority root is the one its cut fixes, and every escrow fact stays linked to the authority at cut 1, which authorized it, after the cut advances to 2.
  * `DocumentBinding`: the escrow root is the root of its facts, the agreement digest binds the pinned document, and every escrow fact carries that digest.
* **`AnchorConsumption.tla`.** A bounded model of ledger replicas consuming anchor finality with a weighted committee (`[4,1,1,1]`, `W = 7`, `q = 5`), equivocating signers of total weight at most `f`, and each replica folding the final prefix. It shows that the refusal rule must be "refuse once vetoing weight exceeds `W − q + f`" (the `CR-7` rule `W − q` fails under one equivocating signer, `AnchorConsumption-mutant.cfg`), and that Chronolog's `decideDomain` cut is not monotone, so a consumer must ratchet it to `max(last cut, FT)` (`AnchorConsumption-rawcut.cfg` fails `CutMonotone`). Both findings went to Chronolog main for batch5.

### 6.3 Acceptance tests

Acceptance targets. The last column names the test that covers each today; a target with "none" has no test. IDs TS-06 and TS-08 are not used.

| ID | Scenario | Required assertion | Test |
|---|---|---|---|
| **TS-01** | **Late-authored fact in an economic domain** | Anchor policy with `slackMs = 50`; fact `F` with `authorTime = 100`. (a) Signers list `F` in statements dated ≤ `150`: `F` is shown provisionally before the cut reaches it, is accepted, folds at its authored position and sees `effectiveTimeMs === 100n`. (b) `n − q + 1` signers first list it only after their statements dated ≥ `150`: `F` is refused with code `late`, never enters the final prefix, and its provisional effect is withdrawn as an ordinary rejection. | none |
| **TS-02** | **Authored order** | Two transitions on one escrow, `F_later` (`authorTime = 500`) and `F_earlier` (`authorTime = 100`), received in either order: `F_earlier` folds first on every replica; equal times tie-break by `factId`. | partial: `examples/escrow-demo/escrow-demo.test.ts` (concurrent double spend converges on the earlier spend) |
| **TS-03** | **Client clock manipulation bounded on economic expiry** | Escrow deadline `t = 1000`, `slackMs = 50`. A release signed at real time `1100` but backdated to `authorTime = 900`, first listed after the signers' statements dated ≥ `950`, is refused with code `late` and the escrow is not released. A release with honest `authorTime = 1050` folds and is rejected with `escrow:expired`. | partial: `examples/escrow-demo/escrow-demo.test.ts` (release at the deadline refused `escrow:expired`); the `late` half has none |
| **TS-05** | **Mixed-domain document-digest invariance** | In one page log (`collab`, `ledger`), lock an escrow bound to a signed agreement statement committing `doc_v1`. Inject a backdated offline edit into `collab` above its final cut. `collab`'s document changes; the ledger topic state and the escrow check are bit-for-bit unchanged. | partial: `examples/escrow-demo/escrow-demo.test.ts` via `runEscrowDemo` (a later, not backdated, edit leaves the ledger state unchanged) |
| **TS-07** | **Checkpoint cold boot** | Install a Chronolog checkpoint of the ledger domain at final cut `T`, then fold tail facts. (a) The new replica's final state equals the source's and full replay's. (b) A claim signed by a writer is refused (`CHECKPOINT_CLAIMER_UNTRUSTED`). (c) The new replica holds no history before `T`. | partial: `examples/escrow-demo/escrow-demo.test.ts` (`checkpoints`: (a) against the source, (b), (c)); comparison with full replay has none |
| **TS-09** | **Lagging execution certificate** | A `CertifiedFrontier` with `inputFrontier` at `T_in` and `execution` at `T_exec < T_in` verifies when `executedInputFrontier` is at `T_exec` and `tipAncestry` links `T_exec` to `T_in`. It fails when `executedInputFrontier` is missing, its hash differs from `executionFrontier.inputFrontierHash`, or `tipAncestry` does not connect the two. `executionFrontierHash` is the same with or without local diagnostics. | none |
| **TS-10** | **Receipt vs. anchor closure** | Every peer receives the facts while the signers publish nothing: stability stays `'provisional'` and writes still show at once. Let the signers move the cut to `finalThroughMs`, then inject a backdated edit `<= finalThroughMs`: it is refused with code `late` (`refusalOf`), and facts below the cut turn final. With finality `none`, nothing ever becomes final. | partial: `examples/escrow-demo/escrow-demo.test.ts` and `examples/committee-demo/committee-demo.test.ts` (provisional until enough signers anchor, then final); the `late` and `none` halves have none |
