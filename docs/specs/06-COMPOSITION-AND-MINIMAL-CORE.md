# 06 — Composition Across Sovereign Authorities, The Minimal Core & Roadmap

**Status:** Active foundational specification (Pass 4, 2026-12-14, on Chronolog main `a20f857a`).  
**Central Question:** *Under what conditions may one authority rely on another, how does finality evidence travel with an export, what does the Minimal Core demonstration show, and what are the Phase 0–7 roadmap and the golden vector suite?*  
**Companion Specifications:** [`00-CHRONOLOG-REFACTORS.md`](00-CHRONOLOG-REFACTORS.md) · [`01-COMPUTATION-AND-EVIDENCE.md`](01-COMPUTATION-AND-EVIDENCE.md) · [`02-TEMPORAL-SEMANTICS.md`](02-TEMPORAL-SEMANTICS.md) · [`03-RESOURCES-AND-AUTHORITY.md`](03-RESOURCES-AND-AUTHORITY.md) · [`04-EXECUTABLE-TRANSITION-SEMANTICS.md`](04-EXECUTABLE-TRANSITION-SEMANTICS.md) · [`05-AUTHENTICATED-STATE-AND-WITNESSES.md`](05-AUTHENTICATED-STATE-AND-WITNESSES.md)  
**Upstream Foundations (Chronolog main `a20f857a`):** `docs/SHARING.md` · `docs/FINALITY.md` and `peer-session/src/log-anchors.ts` (anchor finality) · [proofs/sequence/README.md](file:///home/werg/chronolog/proofs/sequence/README.md) · `chronolog/effects`

> **Ownership ([Spec 00 §2.1](00-CHRONOLOG-REFACTORS.md)):** this document owns `BilateralAgreementCore`, `SignedBilateralAgreement`, `ExportAudience`, `CertifiedExportCore`, `ExportCommitmentOpening`, `CertifiedExport` and `verifyCertifiedExport` (§1), the `bft-qc` evidence transcript (`CommitteeMember`, `CommitteeConfig`, `CommitSignable`, `ExecutionSignable`, `SettlementQC`, `committeeConfigHash`, `verifySettlementQC`; §2), the Minimal Core demonstration (§3), the Phase 0–7 roadmap (§4), the 11 golden conformance vectors (§5) and the repository layout (§6). The code types are in `packages/core/src/types.ts`; the verifiers in `packages/core/src/evidence.ts`.
>
> **Imported schemas:** the domain record, `VerifierBinding` and `AnchorPolicy` from [Spec 00 §3](00-CHRONOLOG-REFACTORS.md). `InputFrontier` (`FinalCutInput`), `ExecutionFrontier` and `CertifiedFrontier` from [Spec 02](02-TEMPORAL-SEMANTICS.md); checkpoints are Chronolog's `chronolog-log-checkpoint/v2`. `EscrowDatum`, `EscrowRedeemer`, `VersionedObject`, `OwnershipGuard`, `IntentBody`, `TransitionIntent` and the staged execution pipeline from [Spec 03](03-RESOURCES-AND-AUTHORITY.md). `ClaimBundle`, `VerifiedClaim`, `ClosedVerifiedClaim`, `FinalityFaultModel`, `PolicyContext`, `AvailabilityClaim` and `AcceptancePolicy` from [Spec 01](01-COMPUTATION-AND-EVIDENCE.md). `CRL`, `crl-interpreter.wasm`, `nanoda-lean4.wasm`, `chronolog-proof-cert/v2` and `escrow_v1` from [Spec 04](04-EXECUTABLE-TRANSITION-SEMANTICS.md). The ledger tables tree and its root, `TransitionWitness` and `verifyStep` from [Spec 05](05-AUTHENTICATED-STATE-AND-WITNESSES.md). `ProllyProof` (`chronolog-prolly-proof/v1`) and `verifyProllyProof` from Chronolog (`@chronolog/peer-session`); the finality certificate (`FinalityCertificate`, `verifyFinalityCertificate`) from Chronolog `542bbc31`, vendored in `packages/core/src/chronolog-finality/` (Spec 00 §3.3).
>
> **Codec ([Spec 00 §2.2–§2.3](00-CHRONOLOG-REFACTORS.md)):** every canonical structure below is encoded with `encodeLedgerCbor` / `decodeLedgerCbor` and hashed per the preimage registry. No wire tag freezes until the Lean 4 and TypeScript reference evaluators pass the golden vectors (§5).

---

## 1. Composition Across Sovereign Authorities — Narrow Certified Exports

**Status at `a20f857a`.** `verifyCertifiedExport` is evidence only. The page-log reducer refuses every `certified-export` read-only reference with `export:invalid_ref`, because it gives the kernel no exports and no export policy (`packages/ledger-program/src/reducer.ts`). A bundle's coverage is a `FinalCutInput`, which carries the source domain's Chronolog finality certificate; the verifier refuses a cut whose certificate Chronolog's verifier did not accept (`env.finalCuts`, from `verifyFinalCuts`). Both input certifications must still be `bft-qc` commit QCs (`committee-quorum`), and the claim's ordering fault model is the commit QC's. Accepting an export on its finality certificate alone, without a commit QC, and admitting exports in the page-log flow, are open items.

### 1.1 Why narrow certified exports beat general foreign-state interpretation

Chronolog's verified sharing ([SHARING.md](file:///home/werg/chronolog/docs/SHARING.md)) rests on four principles:

1. **Receiver-selected verification:** a consumer verifies exact inputs, pinned code or a qualified proof; it never trusts a publisher to compute a result.
2. **Explicit coverage:** every shared claim binds the exact authenticated cut it was derived over; incomparable cuts surface as `reconciling`.
3. **Independent disclosure policy:** source governance controls what is disclosed; target governance decides what rights those facts confer.
4. **Provisional vs. settled truth:** computation correctness is orthogonal to whether unseen source facts may still arrive.

Letting reducers in log `B` read or interpret arbitrary state of log `A` is the wrong abstraction:

| Failure mode of general foreign-state interpretation | Narrow `CertifiedExport` |
| :--- | :--- |
| **Execution-engine coupling:** `B` must host `A`'s reducer runtime, fuel rules and schema versions. | `B` verifies a fixed-format export, a Chronolog prolly proof of one entry under the source's tables root, and a `ClaimBundle`. No foreign reducer runs. |
| **Witness and disclosure bloat:** a foreign query can disclose whole histories. | One self-contained statement with an inclusion proof for one table entry. |
| **Prefix-stability violation:** ambient foreign observations change after the consumer settles. | Exports enter only as explicit input bytes of a fact. |
| **Blurred authority:** implicit reads hide whose governance and recovery rules the consumer trusted. | Every export passes an explicit destination `AcceptancePolicy` (§1.4). |

Representative claim types (`CertifiedExportCore.claimType`): `escrow-funded`, `escrow-released`, `escrow-refunded`, `resource-locked`, `transition-accepted`, or a namespaced custom string.

### 1.2 `CertifiedExport` schema and its four digests

| Identifier | Formula ([Spec 00 §2.2](00-CHRONOLOG-REFACTORS.md)) | Meaning |
| :--- | :--- | :--- |
| **`documentDigest`** | Optional `bstr(32)`: SHA-256 of the canonical document bytes | The underlying document, independent of CAS links or framing. |
| **`documentRef`** | Optional `CasRef = ['cas', bstr(32)]` | The Chronolog CAS node holding the document. |
| **`payloadDigest`** | `SHA-256("chronolog-ledger/export-payload/v1" ‖ encodeLedgerCbor(payload))` (`exportPayloadDigest`) | The claim payload. |
| **`exportId`** | `SHA-256("chronolog-ledger/export-core/v1" ‖ encodeLedgerCbor(core))` (`exportId`) | The whole core: source, claim type, digests, audience, expiry, `stateKey`, `singleUse`. |

```ts
export type Bytes32 = Uint8Array
export type CasRef = readonly ['cas', Bytes32]
export type U64 = bigint

export interface ExportAudience {
  readonly targetLogId: Bytes32 | null            // required destination log, or null for any
  readonly targetDomainId: string | null          // required destination domain, or null for any
}

export interface CertifiedExportCore {
  readonly format: 'chronolog-certified-export/v1'
  readonly sourceLogId: Bytes32
  readonly sourceDomainId: string
  readonly sourceTopic: string                     // the topic holding the ledger state (e.g. 'ledger')
  readonly sourceTable: 'objects'                  // the ledger table the state proof opens
  readonly claimType:
    | 'escrow-funded' | 'escrow-released' | 'escrow-refunded' | 'resource-locked' | 'transition-accepted'
    | (string & {})
  readonly documentDigest: Bytes32 | null
  readonly documentRef: CasRef | null
  readonly payloadDigest: Bytes32
  readonly targetAudience: ExportAudience | null
  readonly expiresAtMs: U64 | null                 // compared with the policy context's time (§1.3 step 3)
  readonly stateKey: Uint8Array                    // the object id; the opened tree key is 'objects/<hex stateKey>'
  readonly singleUse: boolean                      // a single-use right: the destination records a consumed marker
}

export interface ExportCommitmentOpening {
  readonly stateProof: ProllyProof                 // Chronolog chronolog-prolly-proof/v1 of 'objects/<hex stateKey>'
                                                   // under the tables root (ExecutionFrontier.domainStateRoot)
  readonly checkpointHeader?: string               // optional: the JSON of a Chronolog checkpoint header whose
                                                   // sourceTopic state names that tables root
}

export interface CertifiedExport {
  readonly core: CertifiedExportCore
  readonly exportId: Bytes32
  readonly payload: Uint8Array | null              // optional inline payload, decoded with a 16 KiB cap
  readonly opening: ExportCommitmentOpening
  readonly claimBundle: ClaimBundle                // Spec 01
}
```

`ProllyProof` and `verifyProllyProof(root, proof, options)` are Chronolog's (`@chronolog/peer-session`, format `chronolog-prolly-proof/v1`): a single-entry inclusion or absence proof against a prolly root header. The ledger has no proof format of its own.

### 1.3 `verifyCertifiedExport`

`verifyCertifiedExport(obj, policy, env): ExportResult` (`evidence.ts`). The environment (`ExportEnvironment`) carries the verifier's own pins, never taken from the bundle: `committee`, `finalCuts` (the bundle's certificates as `verifyFinalCuts` accepted them, keyed by `finalityCertificateRef`; the check is async over the CAS holding them, so it runs before this synchronous verifier), `contractHash`, `programHash`, `configHash`, optional `genesisRoot`, `verifySignature`, `replay`, `verifyValidityProof`, `verifyRetention`, `verifyAncestry`, `verifiedDependencies`, `checkRecord`; the destination `targetLogId` and `targetDomainId`; and either `{closedEnvironment: true, policyContext: ClosedPolicyContext}` or `{closedEnvironment: false, policyContext: LocalPolicyContext, observations?, localDependencies?}`.

Steps, in order:

1. **Core.** `format`, `sourceTable`, fixed-size fields and `exportId(core) === obj.exportId`; otherwise `export:invalid_core_hash`. If `payload !== null`, `exportPayloadDigest(decodeLedgerCbor(payload, 16384)) === core.payloadDigest`; otherwise `export:invalid_payload_hash`.
2. **Audience.** A non-null `targetLogId` / `targetDomainId` must equal the environment's; otherwise `export:audience_mismatch`.
3. **Expiry.** With `expiresAtMs !== null`, reject `export:expired` when `now >= expiresAtMs`, where `now` is `policyContext.committedTimeMs` (closed) or `policyContext.verifierClockMs` (local).
4. **Execution root.** The bundle must have `execution` and `certifiedFrontier.execution`, its coverage must be a `final-cut` input whose `inputFrontierHash` equals that of `executedInputFrontier`, `executionFrontier` must equal `execution`, and `execution.inputFrontierHash` must hash the coverage. Without a `replay` hook, the execution certification must be `committee-exec-cert` or `validity-proof`. Otherwise `export:unauthenticated_execution_root`.
5. **Source binding** (`export:invalid_claim_bundle`). A trust anchor for `sourceLogId` (`policyContext.trustAnchors.recognizedLogs`); the coverage's `logId`, `domainId` and `contractHash` equal to `sourceLogId`, `sourceDomainId` and the pinned `contractHash`; the subject's `programHash` and `configHash` equal to the pins; the anchor's pinned authority root (against `subject.authorityRoot`) and pinned committee keys, if set; and a `stateOrValueRef` of kind `certified-export` naming `exportId` with `claimedOutputDigest === payloadDigest`. Both input certifications must be `committee-quorum`. The coverage's certificate must be in `env.finalCuts` for the same log and domain, with an authority cut equal to `authorityLink.authorityCutMs` (`verifiedCut`). The commit QC over the coverage must verify (`verifyInputQC`). The tip (`certifiedFrontier.inputFrontier`) must be a `final-cut` input of the same log, domain and contract, with a verified certificate and a verifying commit QC; a tip other than the coverage must have a later `finalThroughMs` and a `tipAncestry` from the coverage to the tip that `verifyAncestry` accepts.
6. **Computation.** A `validity-proof` certification needs a matching `ProofReceipt` and `verifyValidityProof`; a binding mismatch is `CORROBORATION_BINDING_MISMATCH`. A `replay` result must start at `genesisRoot` and reproduce the execution frontier (`local-replay`). Otherwise a `committee-exec-cert` whose `executedThroughMs` is the coverage's `finalThroughMs` is checked with `verifySettlementQC` and accepted only if the policy explicitly allows `committee-attested`. Failures are `export:unauthenticated_execution_root`.
7. **Opening** (`proofRecord`). A `checkpointHeader`, if present, must parse as JSON whose `state.topics` holds an entry `[sourceTopic, …, {tables}]` with `tables` = `cas:sha256-<hex of execution.domainStateRoot>`; otherwise `export:bad_opening_chain`. The state proof must be an inclusion proof (`export:wrong_proof_kind`) that Chronolog's `verifyProllyProof` accepts against that tables root, with expected key `utf8('objects/' + hex(stateKey))`, order-keyed mode and domain `chronolog-ledger/tables/v1` (`export:bad_prolly_proof`). A proven value that does not decode is `export:bad_opening_chain`.
8. **Record binding** (`export:core_binding_mismatch`). The proven value is the hex text of a `VersionedObject`'s canonical CBOR. Its `objectId` must equal `stateKey`, its `domainId` must equal `sourceDomainId`, and its datum must be a map whose `exportId` equals `obj.exportId`. `checkRecord`, if given, must also pass.
9. **Policy.** The result is a `ClosedVerifiedClaim` (closed) or a local handle; its ordering fault model is `bft-qc` with the commit QC's weights. `policy` is evaluated with `evaluateClosedAdmissionPolicy` or `evaluateLocalAcceptancePolicy`; anything but `accepted` is `export:policy_rejected`.

A `HostFaultError` is rethrown. A `TypeError` or `RangeError` from malformed input becomes the code of the current step.

Exports open only `objects` entries; payouts are effect intentions released by `chronolog/effects` (Spec 00 §3.2), which is the ledger's outbox.

### 1.4 Consumed-export markers and the two verification environments

The kernel (`executeTransition`, `packages/ledger-program/src/kernel.ts`) admits a `certified-export` read-only reference only when its context supplies the export (`exports`), a `ClosedAcceptancePolicy` (`exportPolicy`) and an `exportVerifier` (a closed `ExportEnvironment` without the target, so its `finalCuts` are verified beforehand); otherwise `export:invalid_ref`. It runs `verifyCertifiedExport` with the ledger's own log and domain as target and the fact's effective time as `committedTimeMs`, and refuses with the verifier's code. For a `singleUse` export it refuses one already in the `consumedExports` table (`export:already_consumed`) or referenced twice in one transaction (`export:duplicate_in_tx`), and on commit inserts `exportId → {consumedTxId, consumedAtMs, sourceLogId, sourceDomainId}` (`ExportMarker`, tree key `consumed-exports/<hex exportId>`, `consumedAtMs` = the consuming fact's `authorTime`). Multi-use exports record nothing. The page-log reducer supplies none of the three, so on a page log every export reference is refused.

| Property | Closed admission (`closedEnvironment: true`) | Local verification |
| :--- | :--- | :--- |
| **Where it runs** | In the kernel, for a transition carrying export references. | On a device or in an offline verifier. |
| **Inputs** | The export and its `ClaimBundle`, the pinned policy and `exportVerifier` pins, and a `ClosedPolicyContext` whose `committedTimeMs` is the transition's effective time (its fact's `authorTime`). | A `LocalPolicyContext` (`expectedSubject`, `trustAnchors`, `verifierClockMs`, optional `activeReadBarrier`) and optional `LocalObservations` (availability, freshness, local halt). |
| **Forbidden** | Local clocks, network queries, cache presence, dispatch state, unpinned registries. | Persisting a local snapshot as a verified handle, or feeding local observations back into closed execution. |
| **Replay** | The same bytes give the same outcome on every replica. | Re-evaluates as clocks, availability or anchors change. |

### 1.5 Taxonomy of cross-authority trust relationships

Shared codecs do not collapse distinct trust architectures. Every integration states which relationship applies across the four boundaries (governance, execution, agreement, disclosure):

| Relationship | Ultimate settlement authority | Boundaries | Data availability | Economic recognition |
| :--- | :--- | :--- | :--- | :--- |
| **Sovereign Peer** | The peer's own governance and declared finality. | All four independent of the consumer. | Consumer needs the export bytes and verified execution evidence; history retention is the source's. | Through the destination `AcceptancePolicy`; single-use rights need destination consumed markers. |
| **Rollup** *(Phase 7)* | Parent-enforced validity, ordering and settlement. | Child constrained by the parent's verifier; the parent enforces exit. | Complete child batch data on the parent. | A checkpoint on a parent is only an anchor; rollup status needs parent-enforced validity and unilateral exit. |
| **Validium** *(Phase 7)* | Parent-enforced validity plus external DA. | Parent enforces validity proofs; DA and disclosure stay off-parent. | External DA committee or local possession. | Carries the DA dependency in `AvailabilityClaim` (`externally-retained`). |
| **Private Side Log** | The side log's encrypted authority and key-group model. | Confidentiality boundary (encrypted key-group domains). | Group members retain private history. | Interacts with public domains through selective-disclosure exports. |
| **Application / Audit Fork** | Successor genesis governance (`FORKS.md`). | Shared ancestry up to the fork cut. | The fork origin pins the source history manifest. | **No automatic recognition** ([Spec 03 §4.4](03-RESOURCES-AND-AUTHORITY.md)). |
| **Recognized Economic Authority** | Issuance / redemption / migration authority pinned in resource policy ([Spec 03 §4.2](03-RESOURCES-AND-AUTHORITY.md)). | Separates resource identity, issuance and redemption authority. | Verifiable lineage to recognized issuance or migration. | Moves only through an explicit migration directive (Phase 4 design, [Spec 03 §4.3](03-RESOURCES-AND-AUTHORITY.md); no code). |
| **Replica** | Same log, same pinned rules, same domain records. | Identical. | `history-complete` or `continuation-complete` copy. | Not composition: independent verification of the same authority. |

---

## 2. `bft-qc` Evidence: the `SettlementQC` Transcript

A domain names its finality verifier in its domain record (Spec 00 §3.1). `bft-qc` is one kind: a fixed, weighted ML-DSA-65 committee signs QCs. It requires the `settled-sequence` lane, which Chronolog main lacks (Spec 00 §5.1, ask 5), so a replica refuses a `bft-qc` declaration (`FINALITY_VERIFIER_UNSUPPORTED:bft-qc`). At `a20f857a` a QC is **offline evidence only**: it never feeds a fold or decides finality. A committee that produces QCs is an untrusted evidence producer; the pinned verifier checks them. There is no settlement RPC, and no ordinary flow waits for a QC.

### 2.1 Committee configuration and signables

The `signerBitmap` lives only in `SettlementQC`, never in a signed body, so the signed hash does not depend on which quorum signed.

```ts
export interface CommitteeMember {
  readonly principalId: Bytes32     // principalId(pubKey); strictly ascending, unique
  readonly pubKey: Uint8Array       // ML-DSA-65 public key, 1,952 bytes
  readonly weight: U64              // 1 .. 2^64 - 1
}

export interface CommitteeConfig {
  readonly members: readonly CommitteeMember[] // non-empty
}
```

`committeeConfigHash = SHA-256("chronolog-ledger/committee/v1" ‖ encodeLedgerCbor(committeeConfig))`. `validateCommitteeConfig` refuses an empty roster, extra keys, a wrong key length, a `principalId` that is not the hash of `pubKey`, unsorted or duplicate members, or a weight outside `1 .. 2^64 − 1` (`qc:invalid_config`), and a total weight above `2^64 − 1` (`qc:weight_overflow`).

Every signature is ML-DSA-65 (FIPS 204), checked with `verifyMLDSA65Sync` unless the context supplies `verifySignature`, over one of two 32-byte preimages:

```ts
export interface CommitSignable {          // a commit QC: a certified input cut
  readonly logId: Bytes32
  readonly domainId: string
  readonly contractHash: Bytes32
  readonly committeeConfigHash: Bytes32
  readonly finalThroughMs: U64
  readonly statementHash: Bytes32
  readonly inputFrontierHash: Bytes32
  readonly predecessorHash: Bytes32 | null
}

export interface ExecutionSignable {       // an execution QC: the state folded over an executed cut
  readonly logId: Bytes32
  readonly domainId: string
  readonly contractHash: Bytes32
  readonly committeeConfigHash: Bytes32
  readonly executedThroughMs: U64
  readonly executedInputFrontierHash: Bytes32
  readonly executionFrontierHash: Bytes32
  readonly domainStateRoot: Bytes32         // the tables root of the folded ledger state
}
```

```text
settlementCommitPreimage     = SHA-256("chronolog-ledger/qc-commit/v2" ‖ encodeLedgerCbor(CommitSignable))
executionAttestationPreimage = SHA-256("chronolog-ledger/qc-exec/v2"   ‖ encodeLedgerCbor(ExecutionSignable))
```

Two uses fill the fields differently:

* **Export evidence** (`verifyCertifiedExport`, `verifyInputQC`): the commit signable is built from a `FinalCutInput` and its certificate (`finalCutOf`): `finalThroughMs` = `certificate.cut.finalThroughMs`, `statementHash` = the certificate's ref (`finalityCertificateRef`, 32 bytes), `predecessorHash` = `certificate.start.verifierStateRoot` or null, `inputFrontierHash` = `inputFrontierHash(input)`, `contractHash` = the input's (non-null). The execution signable's `executedInputFrontierHash` is `e.inputFrontierHash`, `executionFrontierHash` is `executionFrontierHash(e)` and `domainStateRoot` is `e.domainStateRoot`, the source's tables root.
* **Page-log evidence** (`examples/committee-demo`): `contractHash` is the ledger binding's `programHash`, `executedThroughMs` the final cut, `executedInputFrontierHash` the cut hash (`chronolog-ledger/page-log-cut/v1` over the log, domain, cut time and accepted facts), `executionFrontierHash` Chronolog's checkpoint state root, and `domainStateRoot` the tables root of the final ledger state.

### 2.2 `SettlementQC` and `verifySettlementQC`

```ts
export interface SettlementQC {
  readonly format: 'chronolog-settlement-qc/v1'
  readonly qcKind: 'commit' | 'execution'
  readonly committeeConfigHash: Bytes32
  /** LSB-first: member i is byte (i >> 3), bit (i & 7); length ceil(n / 8). */
  readonly signerBitmap: Uint8Array
  /** One ML-DSA-65 signature (3,309 bytes) per set bit, in ascending member order. */
  readonly signatures: readonly Uint8Array[]
}
```

`verifySettlementQC(signable, qc, committee, ctx)` with `ctx: QCContext = {logId, domainId, contractHash, throughMs, verifySignature?}` returns `{ok: true, signedWeight, totalWeight, indices}` or the first failure:

1. **Committee and format:** `validateCommitteeConfig` (`qc:invalid_config`, `qc:weight_overflow`); `qc.format` (`qc:invalid_config`).
2. **Context:** the signable has no `signerBitmap`; `qc.qcKind` matches the signable (execution iff it has `executedThroughMs`); `logId`, `domainId`, `contractHash` and the cut (`finalThroughMs` or `executedThroughMs`) equal the context; `qc.committeeConfigHash` and `signable.committeeConfigHash` equal `committeeConfigHash(committee)`. Otherwise `qc:context_mismatch`.
3. **Bitmap:** length `ceil(n / 8)` (`qc:bitmap_length`); bits `j >= n` zero (`qc:nonzero_bitmap_padding`).
4. **Count and length:** one signature per set bit (`qc:sig_count_mismatch`), each 3,309 bytes (`qc:invalid_sig_length`).
5. **Weight:** `signedWeight * 3 > totalWeight * 2` in exact `bigint` arithmetic (total at most `2^64 − 1`); otherwise `qc:insufficient_weight`.
6. **Signatures:** the signable's fields must be 32-byte digests and `u64` values (`qc:context_mismatch`); every set member's signature must verify over the preimage for `qcKind` (`qc:invalid_signature`).

`decodeSettlementQC` reads the strict CBOR; `verifyInputQC(input, qcCbor, committee, verifySignature?)` builds the commit signable from a `FinalCutInput` (§2.1) and returns `qc:context_mismatch` for an input with no `contractHash` or a certificate that is not on the authored-order lane.

### 2.3 The `[4, 1, 1, 1]` vector and fault models

`verifySettlementQC` must pass this asymmetric vector. The threshold is proved for it in Lean (`weighted_quorum_4111`, `WeightedQuorum.lean`), the golden vector suite checks it against the Lean oracle (`crl-oracle weighted-qc`), and `examples/committee-demo` runs it end to end. When weighted anchor signers land upstream (Spec 00 §5.2, `CR-7`), `decideDomain` must give the same answers for the first three rows; the padding row applies only to the QC verifier.

| Committee weights | `totalWeight` | Signer subset | `signedWeight` | `3 * signedWeight > 14`? | Required result |
| :--- | ---: | :--- | ---: | :--- | :--- |
| `[4n, 1n, 1n, 1n]` | `7n` | `{1, 2, 3}` | `3n` | `9 > 14` (false) | **Reject (`qc:insufficient_weight`)** |
| `[4n, 1n, 1n, 1n]` | `7n` | `{0}` | `4n` | `12 > 14` (false) | **Reject (`qc:insufficient_weight`)** |
| `[4n, 1n, 1n, 1n]` | `7n` | `{0, 1}` | `5n` | `15 > 14` (true) | **Accept** |
| `[4n, 1n, 1n, 1n]` | `7n` | `{0, 1}` with pad bit set (`0x13`) | `5n` | — | **Reject (`qc:nonzero_bitmap_padding`)** |

A claim backed by `bft-qc` evidence records `FinalityFaultModel = { kind: 'bft-qc', committeeConfigHash, quorumWeight, totalWeight }` with `3 * quorumWeight > 2 * totalWeight` ([Spec 01](01-COMPUTATION-AND-EVIDENCE.md)). No crash-fault (Raft-style) verifier exists; one would need its own specification, proof and qualification suite.

### 2.4 Signature bytes, PQ posture and the proof-verifier registry

#### Signature-byte arithmetic (not measured transport frames)

An ML-DSA-65 signature is **3,309 bytes** (3,312 as a CBOR `bstr`). The signature payload of an equal-weight quorum of $k = \lfloor 2n/3 \rfloor + 1$ signers is $3{,}312 \times k + \lceil n/8 \rceil$ bytes:

| Validators (`n`) | Faults (`f`) | Quorum (`k`) | Signature bytes (`k * 3,312 + ⌈n/8⌉`) |
| ---: | ---: | ---: | ---: |
| **4** *(Minimal Core)* | 1 | 3 | 9,937 B (~9.7 KiB) |
| **7** | 2 | 5 | 16,561 B (~16.2 KiB) |
| **13** | 4 | 9 | 29,810 B (~29.1 KiB) |
| 16 | 5 | 11 | 36,434 B (~35.6 KiB) |
| 64 | 21 | 43 | 142,424 B (~139.1 KiB) |
| 128 | 42 | 86 | 284,848 B (~278.2 KiB) |
| 256 | 85 | 171 | 566,384 B (~553.1 KiB) |

Under an anchor policy each signer instead adds one 3,309-byte signature per anchor statement, and one statement covers up to `MAX_ANCHOR_COVERS = 4096` facts. **Phase 4 benchmark requirement:** before closing Phase 4, measure end-to-end bytes (facts, deciding anchor statements, peer framing), ML-DSA-65 anchor verification time on Node.js, Chromium and `workerd`, and storage growth over 10,000 final-cut advances.

#### Post-quantum posture

| Role | Phases 0–4 baseline | Phase 5+ |
| :--- | :--- | :--- |
| Long-lived identities and authority | ML-DSA-65 (FIPS 204), 32-byte `principalId` | Kept |
| User `TransitionIntent` auth | ML-DSA-65 | Kept; optional client-side zk |
| Finality signers (notary, owners or committee) | ML-DSA-65 per hash-chained anchor statement (`chronolog/anchor/v1`); `bft-qc` evidence: `SettlementQC` | Optional periodic compressed checkpoints |
| Checkpoint and export evidence | Replay, Chronolog checkpoints (`chronolog-log-checkpoint/v2`), deciding anchor statements; `bft-qc` evidence: execution QC | Validity proof from a registered backend |
| Confidentiality / private domains | ML-KEM-768 (FIPS 203) + `hkdf-aes-256-gcm` (key-tagged TreeKEM) | Kept |
| Proof-system commitments | Not on the value-bearing critical path | Further backends qualified in Phase 5 |

Chronolog ships a qualified transparent STARK reference pipeline in [proofs/sequence/README.md](file:///home/werg/chronolog/proofs/sequence/README.md) ([`proofs/sequence/qualification.json`](file:///home/werg/chronolog/proofs/sequence/qualification.json)):

| Recorded metric (`proofs/sequence/qualification.json`) | Upstream baseline |
| :--- | ---: |
| Authentication receipt size | 223,765 B (~218.5 KiB) |
| Projection receipt size | 224,537 B (~219.3 KiB) |
| Warm Node.js verification | 302 ms |
| Warm Chromium verification | 126 ms |
| Warm Cloudflare `workerd` verification | 90 ms |
| Cold Cloudflare `workerd` verification | 239 ms |

A `proofs/sequence/` receipt proves a sequence projection relation. It is not a compressed quorum certificate, and this specification makes no QC-versus-STARK performance claim.

#### The proof-verifier registry

`LedgerProofBackendRegistry` (`packages/runtime/src/proof-backend.ts`) holds proof backends by descriptor. `register` refuses an invalid descriptor (`PROOF_BACKEND_INVALID`) or a second backend with the same id (`PROOF_BACKEND_ALREADY_REGISTERED`). `verifyValidityProofExecution(statement, receipt, pins)` checks a one-step ledger proof (`LedgerStepStatement`, whose pre and post state are tables roots; its binding's input hash, `chronolog-ledger/step-input/v3`, commits to the cut, fact, transaction, pre-state and the fact's Chronolog request key; its claimed output is `effectsDigest` v2, which binds each effect intention to its Chronolog effect id) against the verifier's own pins (`expected` descriptor, `preStateDigest`, `fuelBudget`) and returns a `validity-proven` computation fact, or `PROOF_BACKEND_UNKNOWN`, `PROOF_BACKEND_MISMATCH`, `PROOF_RELATION_MISMATCH`, `PROOF_FUEL_INVALID`, `PROOF_RECEIPT_INVALID` or `CORROBORATION_BINDING_MISMATCH`. The only backend is `createReferenceStepProofBackend` (`reference-escrow-release`, security profile `test-only-witness-reexecution`), a test-only witness re-execution of `escrow_v1` Release that must never be registered for value movement (`conformance/phase5-proof.test.ts`). Chronolog's sequence verifier is to be the first real entry; when Chronolog's registry lands in `@chronolog/verify` (Spec 00 §5.2, `CR-8`), this registry becomes a thin adapter over it. Interpreter and proof-verifier registry entries are sealable records in the authority domain (Spec 00 §3.1).

```ts
export type ProofSoundnessModel =
  | 'transparent-pq-128' | 'transparent-pq-conjectured' | 'transparent-classical-96' | 'custom-qualified'

export interface ProofBackendDescriptor {
  readonly backendId: string
  readonly securityProfile: string           // recorded as given; never promoted
  readonly soundnessModel: ProofSoundnessModel
  readonly relationId: Bytes32               // the relation proven
  readonly verifierDigest: Bytes32           // pinned verifier artifact
  readonly imageDigest: Bytes32              // pinned guest or circuit image
}

export interface ProofReceipt {
  readonly backendId: string
  readonly relationId: Bytes32
  readonly publicJournalDigest: Bytes32      // binds the public inputs and claimed output
  readonly receiptDigest: Bytes32            // SHA-256(receiptCbor)
  readonly receiptCbor: Uint8Array
}
```

#### Admission gate for Phase 5 proof backends

1. **No silent security promotion:** [`proofs/common/README.md:25`](file:///home/werg/chronolog/proofs/common/README.md#L25) documents a soundness target below ML-DSA-65's security category. `securityProfile` and `soundnessModel` record it as is and never promote it to 128-bit PQ.
2. **Reviewed QROM + BHT argument before value movement:** before a transparent STARK/IOP backend (Plonky3, WHIR, or a bounded `CRL` transition prover) may authorize value movement or cross-authority settlement, it needs an independently reviewed concrete security analysis for one fixed parameter set, separating:
   * interactive IOP soundness error,
   * classical non-interactive Fiat–Shamir soundness,
   * **Quantum Random Oracle Model (QROM)** Fiat–Shamir soundness,
   * **Brassard–Høyer–Tapp (BHT)** quantum collision bounds on hash commitments ($O(2^{n/3})$ quantum vs. $O(2^{n/2})$ classical),
   * knowledge soundness, recursive composition error, and (if witnesses are shielded) zero-knowledge hiding.

---

## 3. The Minimal Core Demonstration

The Minimal Core is `examples/escrow-demo` and `examples/committee-demo`: a purchase escrow on one hostless Chronolog page log, with no blockchain machinery beyond Chronolog's own primitives.

### 3.1 Scope

| In the demos | Not in the demos |
| :--- | :--- |
| One hostless page log; Alice (buyer) and Bob (seller) each run a replica (`LedgerSession`) and sync peer to peer (`reconcilePeerSessions`). No host stores, relays, orders or finalizes anything. | Economic PoS, staking, inflation, slashing; fee markets, storage rent |
| Two authored-order domains: `collab`, a plain pinned JS document topic (`DOCUMENT_SOURCE`: `append`, `set`), and `escrow`, holding the ledger program (`ledger` topic) and `chronolog/effects` (`effects` topic). | Cross-log bridges and Mainnet configuration |
| Finality by anchors, with `slackMs: 1000`: by default the owners, `committeePolicy([alice, bob], 'all')`; a notary option, `notaryPolicy(key)`; in the committee demo, `committeePolicy(members, 'majority')` for `escrow` only. | NFTs, generalized `DelegateCap`, allowances, synchronous reentrant calls |
| The owner states and seals both domains' records and the CRL registry entry in the authority domain right after genesis (`LedgerSession.declare`); every replica refuses to follow a domain its records do not state as the genesis does. | `CertifiedExport` and `ClaimBundle` in the page-log flow (§1) |
| One fungible test resource, the restricted `escrow_v1` (`Init \| Release \| Refund`), the payout released by `chronolog/effects` in the same fact. | A mixed-evidence UI (`createLiveView`, `evidenceForDomain`: Chronolog `CR-5`, not on main) |
| Carol's offline check of a weighted execution QC over the final state (committee demo). | A replaying offline verifier for a page log (Option A, §3.3) |

### 3.2 Sequence

```mermaid
sequenceDiagram
    participant Alice as "Alice (replica)"
    participant Bob as "Bob (replica)"
    participant Signers as "Anchor signers (owners, notary or committee members)"
    participant Carol as "Carol (offline reader)"

    Note over Alice,Bob: 1. Drafting in collab, concurrently, then sync
    Alice->>Alice: append "Purchase one desk for 100 TEST_USD." (authorTime 110)
    Bob->>Bob: append "Delivery included." (authorTime 120)
    Alice->>Bob: reconcilePeerSessions: both hold the same document
    Alice->>Bob: both sign agreementDigest (documentDigest of the merged text)

    Note over Alice,Bob: 2. Fund: escrow_v1 Init at 200, provisional at once
    Note over Alice,Bob: 3. Late edit by Bob at 230: document changes, ledger state does not
    Note over Alice,Bob: 4. Release at 300 (or Refund at 500): one fact, transition + effects release
    Signers->>Signers: publishAnchors rounds; windows close after slackMs
    Note over Alice,Bob: 5. status final on every replica; finalRelease returns the release
    Signers-->>Carol: committee demo: anchors, checkpoint, ExecutionSignable, SettlementQC
    Carol->>Carol: verifyAttestedState: decideAnchorFinality, checkpoint root, tables root, verifySettlementQC
```

### 3.3 Step by step

#### Step 1 — Drafting and the signed agreement

`openPurchase` builds the log with `createLedgerLog` (Alice creator and owner, Bob admitted as writer), opens the replicas, binds the ledger and effects programs (`LedgerSession.bind`) and the document topic. In `draftAgreement`, Alice appends a paragraph at 110 and Bob one at 120, each on their own replica; each first sees only their own draft; after sync both hold the same document in Chronolog's authored order. The agreement signs `documentDigest = SHA-256(utf8(paragraph texts joined by '\n'))`:

```ts
export interface BilateralAgreementCore {
  readonly documentDigest: Bytes32
  readonly documentRef: CasRef | null
  readonly buyer: Bytes32                   // PrincipalId
  readonly seller: Bytes32                  // PrincipalId
  readonly arbiter: Bytes32 | null
  readonly targetLogId: Bytes32             // the escrow log (prevents cross-log and fork replay)
  readonly targetDomainId: string           // 'escrow'
  readonly authorityCutMs: U64              // must equal the binding config's authorityCutMs
  readonly resourceId: Bytes32
  readonly amount: U256
  readonly deadlineMs: U64                  // Release before, Refund from (authored time)
}

export interface SignedBilateralAgreement {
  readonly core: BilateralAgreementCore
  readonly agreementDigest: Bytes32         // SHA-256("chronolog-ledger/agreement/v1" ‖ encodeLedgerCbor(core))
  readonly buyerSig: Uint8Array             // ML-DSA-65 over signedMessage(agreementDigest)
  readonly sellerSig: Uint8Array
}
```

`signedAgreement` (`packages/runtime/src/ledger-test-kit.ts`) sets `documentRef: ['cas', documentDigest]`, `arbiter: null`, `authorityCutMs: 1` (the default binding config's), `amount: 100`, `deadlineMs: 500`. Both parties sign the hex text of `agreementDigest` (Spec 00 §2.2). Later edits to `collab` cannot change the signed agreement.

#### Step 2 — Funding (`Init`)

`fund` submits `escrowIntent(..., cash(0), {kind: 'Init'})` from Alice's replica at author time 200 (`commandId: 'fund-1'`). The reducer runs the kernel's six stages (`executeTransition`, Spec 03): syntax and profile (1), signatures and authority cut (2), live inputs, references and capabilities (3), conservation (4), predicates, here `escrow_v1` `Init` against the agreement carried in the transition payload (5, Spec 04), and commit (6). The escrow object is created as a `sharedByPredicate` output; the outcome is provisional at once.

#### Step 3 — A late document edit

Bob appends a paragraph at 230. The document digest changes; the ledger state Alice reads (`alice.read()`) stays byte-for-byte the same JSON, tables root included. Escrow state depends only on ledger facts (`transition_preserves_other_domains` in Lean; `MixedDomainIsolation.tla`).

#### Step 4 — Release or Refund

`spend` submits `{kind: 'Release', agreementSignedByBoth: true}` at 300 (before `deadlineMs`, Alice signs) or `{kind: 'Refund'}` at 500 (from the deadline on). The transition writes one effect intention with payload `{kind: 'escrow.released' | 'escrow.refunded', beneficiary, amount, …}`; the same fact carries the matching `effects` release (Spec 00 §3.2). Right after submit: `status` is `provisional`, `provisionalRelease` returns the release, `finalRelease` returns `null`.

#### Step 5 — Finality

`settle` runs anchor rounds (`publishAnchors`, then past `slackMs`, then again) and syncs. Every replica then reports `final`; `finalRelease` returns the release; `readFinal` returns the final ledger state; Alice's and Bob's states are equal. The tests (`escrow-demo.test.ts`) also cover: provisional while one owner has not anchored; release only before and refund only from the deadline; a double spend refused sequentially and, concurrently on two replicas, converging on the earlier spend; the notary policy; a fresh replica from an owner-signed checkpoint, refusing one signed by a writer; every declaration refusal of Spec 00 §3.2; document merge and a refused edit of a missing paragraph.

#### Step 6 — Carol, offline

**Why finality evidence, a program theorem and a state proof are not enough.** Finality evidence for the inputs, a Lean theorem for `escrow_v1` and an inclusion proof against a claimed root `R_2` do not establish that executing those inputs produced `R_2`: a prover can pair valid finality evidence with a proof against an unrelated root `R_fake`. `GV-18` (§5) requires that this is rejected. Carol needs either her own replay or an execution QC she explicitly accepts.

* **Option A — replay (`local-replay`).** Carol pins the genesis, decides the cut from the anchor statements with `decideAnchorFinality`, replays the final facts and reads the result from her own post-state. The export verifier has the hook (`ExportEnvironment.replay`, exercised by `GV-18`), but no example replays a page log offline. Phase 4.
* **Option B — execution QC (`committee-attested`), `examples/committee-demo`.** The committee members are the `escrow` domain's anchor signers (`committeePolicy(members, 'majority')`; the anchor quorum counts members, since weighted anchors are `CR-7`). After the cut is final, each member derives an `ExecutionSignable` from its own replica (`executionSignable`: final checkpoint, `readFinal`, `decideAnchorFinality` over its anchor statements; fields as in §2.1). Members whose signable matches sign `executionAttestationPreimage` until more than two thirds of the weight has signed; `encodeQuorumCertificate` builds the QC. Carol's `verifyAttestedState(evidence, pins)` checks the subject (`evidence:subject_mismatch`), re-decides the cut (`anchor:*`, `evidence:cut_mismatch`), decodes the checkpoint and checks it is that cut's fold with the signed state root (`evidence:checkpoint_invalid`, `evidence:checkpoint_mismatch`), checks that the signed `domainStateRoot` is the tables root of the checkpoint's ledger state (`evidence:state_invalid`, `evidence:state_mismatch`), and verifies the QC (`qc:malformed`, then `verifySettlementQC`). She then reads the payout intention from the checkpoint's ledger state. The demo runs with equal weights (3 of 4 sign) and with `[4, 1, 1, 1]` (weight 5 of 7).

`verifyCertifiedExport` also accepts an execution QC, but only under a policy that explicitly allows `committee-attested` computation (`POLICY_COMMITTEE_ATTESTED`); `POLICY_FINAL_PREFIX` rejects it (`GV-18`).

#### Verifier artifact tiers

No offline bundle size is claimed before Phase 3–4 measurement. Benchmarks separate three tiers:

| Tier | Contents | Installed | Reference |
| :--- | :--- | :--- | :--- |
| **1. Verifier runtime** | `crl-interpreter.wasm`, extended `nanoda-lean4.wasm` (Phase 3), the Tier-1 JS verifier (`encodeLedgerCbor`, Chronolog's `verifyProllyProof`, `verifyMLDSA65Sync`, `decideAnchorFinality`, `verifySettlementQC`) | Once per app, browser or Worker | Phase 3 cross-runtime CI |
| **2. Program packages** | The `escrow_v1` CRL program node and, from Phase 3, the Lean export package of its `chronolog-proof-cert/v2` | Once per deployed program | Upstream fixtures (not a lower bound for CRL): `C/specs/lean/ledger-v1.export` 1,234,093 B, `ledger-v2.export` 1,234,099 B, `chronolog-core.export` 2,343,374 B |
| **3. Per-settlement evidence** | Option A: final facts and anchor statements; Option B: anchor statements, the checkpoint, the signable and the QC; an export: one prolly proof | Per verified settlement | One 3,309-byte signature per anchor statement; QC floor for `n = 4`, `k = 3`: 9,937 B; the committee demo reports QC, checkpoint and anchor counts without asserting them |

---

## 4. Evidence-Gated Phase 0–7 Roadmap, Formal Milestones and Deferred Non-Goals

### 4.1 Roadmap authority

**This section is the implementation schedule for specifications `00`–`06`.** It supersedes any phase assignment in a companion spec. Upstream dependencies refer to Spec 00 §5: the open asks (§5.1) and the port-branch items (§5.2).

| Capability / obligation | Phase | Upstream dependency (Spec 00 §5) |
| :--- | :--- | :--- |
| **11 golden conformance vectors + Lean 4 and TS reference evaluators** | **Phase 0** | — |
| **Restricted ordered resource kernel + `escrow_v1` (`U256`, single escrow)** | **Phase 1** | `CR-3` (modelled in the ledger until it lands) |
| **Policy Lean proofs, `ClaimBundle`/`VerifiedClaim`/`AcceptancePolicy`, effects through `chronolog/effects`, Chronolog checkpoints, mixed-evidence UI** | **Phase 2** | `CR-5`; asks 2, 3, 9 |
| **`crl-interpreter.wasm` called from the economic reducer, extended `nanoda-lean4.wasm` (`chronolog-proof-cert/v2`), stateless `TransitionWitness` (`verifyStep`)** | **Phase 3** | `CR-6`, `CR-8`; asks 4, 6 |
| **Fixed committee anchor policy (`n = 4, 7, 13`), `bft-qc` offline evidence with the `[4,1,1,1]` vector, Carol offline verification (Options A and B), exports in the page-log flow** | **Phase 4** | `CR-7` for weighted anchors |
| **Substantive proof-backend qualification and benchmarks** | **Phase 5** | `CR-8` |
| **Domains on the `settled-sequence` lane (`bft-qc`, `sequencer` verifiers)** | After upstream ships the lane | ask 5 |
| **Stake-weighted economic consensus, fee markets, slashing** | **Phase 6** | — |
| **Mesh, shared sequencer, parent-enforced rollups, validiums (Path C)** | **Phase 7** | — |
| **NFTs, generalized `DelegateCap`, allowances** | **Deferred** *(gated by their own protocol specs and qualification suites)* | — |

**What exists at HEAD:**

* Phase 0: the Lean model and oracle (`formal/lean`) and the TS evaluators (`packages/core`, `packages/crl-ref`, `packages/ledger-program`) agree on the 11 golden vectors (§5), tables roots included (`Prolly.lean` computes the prolly root; `conformance/prolly-parity.test.ts` pins Node against the `chronolog:prolly` builtin).
* Phase 1: the kernel (`executeTransition`) with `escrow_v1`, conservation and staged rejections, on a page log through `LedgerSession`.
* Phase 2: `ClaimBundle` / `AcceptancePolicy` evaluation (`evidence.ts`); payouts through `chronolog/effects` in the same fact; Chronolog checkpoint export and install (`installLedgerCheckpoint`). No mixed-evidence UI.
* Phase 3: `crates/crl-interpreter` and its wasm build, called through `chronolog:wasm` when the binding config says `predicates: 'wasm'` (page-log bindings use `'reference'`, ask 6); three-way transition parity Lean / reference / wasm on the vectors (`conformance/transition-parity.test.ts`, `conformance/arbiter-release-cap.test.ts`); `TransitionWitness` and `verifyStep` (`packages/runtime/src/witness.ts`, `conformance/witness.test.ts`). No `nanoda` checker and no fuzz campaign.
* Phase 4: a fixed committee anchor policy with `n = 4` and offline QC evidence with `[4, 1, 1, 1]` (`examples/committee-demo`); `verifyCertifiedExport` as evidence only, over Chronolog finality certificates (`verifyFinalCuts`, `conformance/finality-certificate.test.ts`); consumed-export markers in the kernel.
* Phase 5: `LedgerProofBackendRegistry` with a test-only backend (`conformance/phase5-proof.test.ts`).
* TLA+: `formal/tla/MixedDomainIsolation.tla` (escrow facts pin an authority cut: `CutPinnedAuthoritySafety`, `DocumentBinding`, `CollabRewindZeroImpactOnResources`) and `formal/tla/AnchorConsumption.tla` (weighted-anchor consumption).

### 4.2 Phase 0–7 delivery plan and decision gates

| Phase | Ledger deliverables | Upstream | Formal milestones | Decision gate |
| :--- | :--- | :--- | :--- | :--- |
| **Phase 0 — Reference Foundation** | Lean 4 (`formal/lean/`) and TS (`packages/core`, `packages/crl-ref`, `packages/ledger-program`) reference evaluators for the ledger CBOR profile, hashing, restricted `U256` resources, `CRL` AST and cost semantics, and `escrow_v1`; **all 11 golden vectors (§5)**. | — | Spec model + 11 vectors | Lean and TypeScript give **bit-identical** bytes, `txId`, tables roots, rejections and payout effects on every golden vector, including `GV-11` (two escrows, one payout), `GV-12` (locked beneficiary output) and `GV-18` (unrelated execution root). Wire tags freeze only after this gate. |
| **Phase 1 — Restricted Ordered Resource Prototype** | Resource kernel on an authored-order page-log domain; `U256` fungible transfers; single-level capabilities (`delegationDepth = 0`); `escrow_v1` (`Init \| Release \| Refund`, restricted single-escrow unencumbered payout); Universal Conservation Checker; a refused transition leaves the state unchanged. | `CR-3` | `FM-1` *(restricted)*, `FM-2a`, `FM-3` *(restricted)*, `FM-4` | Zero-`sorry` Lean proofs for restricted `FM-1`/`FM-2a`/`FM-3`/`FM-4`; full and witness-based (`verifyStep`) execution parity; host faults raise `HostFaultError`, never a rejection code. |
| **Phase 2 — Mixed Domains & Policy Integration** | `collab` and `escrow` as authored-order domains of one page log; the economic reducer as a pinned QuickJS module (`packages/ledger-program`); `ClaimBundle`/`VerifiedClaim`/`AcceptancePolicy` + policy Lean proofs; a mixed-evidence UI once `CR-5` lands; effects through `chronolog/effects`; Chronolog checkpoint restore; multi-escrow payout allocation. | `CR-5`; asks 2, 3, 9 | `FM-1`/`FM-3` *(general)*, `FM-5`, `FM-6`, policy theorems | Late offline edits leave the escrow unchanged (`examples/escrow-demo`), checkpoint install from an owner-signed claim, and `MixedDomainIsolation.tla` green; `tendriller` suite green. |
| **Phase 3 — Portable WASM, Extended `nanoda` & Stateless Witnesses** | Float-free `#![no_std]` Rust `crates/crl-interpreter/` (`crl-interpreter.wasm`) called by the economic reducer through `chronolog:wasm`; `TransitionWitness` (the CAS nodes a transition reads plus its predicate programs; `verifyStep` seeds a memory CAS, re-runs the kernel from the pre-root and compares the post-root; a missing node is `WITNESS_INCOMPLETE`; Spec 05); `chronolog-proof-cert/v2` checked by extended `nanoda-lean4.wasm`; static WASM CI on Node 24, Chromium and `workerd`. | `CR-6`, `CR-8`; asks 4, 6 | `FM-7` | Bit-identical execution and proof checking across Node 24, Chromium and `workerd`; `FM-7` three-way parity (Lean 4, TS reference, `crl-interpreter.wasm`) on ≥100k fuzz cases; measured witness distributions (min/p50/p95/max) on the 100k-object / 10k-principal workload. |
| **Phase 4 — Fixed Committee & Minimal Core Demo** | Fixed ML-DSA-65 committee anchor policy (`n = 4, 7, 13`) for `escrow`; `bft-qc` evidence (`SettlementQC`, execution QC) checked offline, with the `[4, 1, 1, 1]` vector; `CertifiedExport` admitted in the page-log flow with consumed markers; the escrow and committee demos and Carol's offline verifier (Options A and B). | `CR-7` | `FM-2b`, `FM-8` *(all 8 complete)* | `[4, 1, 1, 1]` green for `verifySettlementQC` (and for `decideDomain` once `CR-7` lands); fault-injection and equivocation tests green; wire, CPU and storage benchmarks over 10k final-cut advances recorded; Carol verifies offline on Node, Chromium and `workerd` (Options A and B, rejecting `GV-18`); `pnpm test` green here and the `chronolog` and `tendriller` suites green. |
| **Phase 5 — PQ Proof Experiments (`CR-8`)** | Register a real backend for one bounded `CRL` resource transition; benchmark prover/verifier latency, receipt bytes and memory on Node, Chromium and `workerd` against the `proofs/sequence/` baseline (~224 KB, 90–302 ms); evaluate Plonky3 / WHIR and periodic quorum compression. | `CR-8` | Circuit soundness spec | Practical verifier latency and memory on all 3 runtimes **and** an independently reviewed QROM + BHT security argument for one fixed parameter set before value movement. |
| **Phase 6 — Economic Consensus** | Stake-weighted validator sets (`CR-7` weights), fee policies, objective slashing accounting, weak-subjectivity light-client model, governed validator changes (requires declaration rotation, Spec 00 §3.1). | ask 5 | Validator-change and weak-subjectivity TLA+ | Independent economic and security audit and formal safety/liveness review of validator changes, fee separation and weak-subjectivity bounds. |
| **Phase 7 — Mesh, Shared Sequencer & Rollups (Path C)** | Cross-domain value movement protocols, parent-enforced rollup transition verification, public batch DA obligations, unilateral exit/redemption enforcement, optional validium profiles. | — | Cross-domain conservation and exit proofs | Formally stated availability, validity/dispute and unilateral exit obligations verified end to end without trusted bridge operators. |

### 4.3 The eight formal milestones (`FM-1` – `FM-8`)

| ID | Formal milestone | Tooling | Phase | Phase 0–1 restricted obligation | Phase 2+ general obligation |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`FM-1`** | **Universal conservation** | Lean 4 | Ph 1 / Ph 2+ | Exact checked `U256` fungible conservation `C(a) + M(a) = O(a) + B(a)` across **all** `CRL` predicates, zero dust, and capability residual conservation (`delegationDepth = 0`). | Multi-escrow conservation, and NFT 1-to-1 preservation once NFTs activate. |
| **`FM-2`** | **Unique resource consumption** | Lean 4 + TLA+ | Ph 1 (`FM-2a`) / Ph 4 (`FM-2b`) | **`FM-2a`:** no `(ObjectId, version)` consumed twice in a domain's accepted transitions; no `immutable` object consumed. | **`FM-2b`:** exclusivity under the domain's finality verifier: anchor quorums with `2q > W + f` (`AnchorFinality.tla` upstream; `formal/tla/AnchorConsumption.tla` for weighted anchors once `CR-7` lands), and `bft-qc` with `f < W/3` once the `settled-sequence` lane exists. |
| **`FM-3`** | **Authorization & sound escrow allocation** | Lean 4 | Ph 1 / Ph 2 | State-derived required predicates (no caller-selected predicates), unified `OwnershipGuard`, aggregate capability bounds, and **restricted single-escrow `escrow_v1` soundness** (`Init` bilateral signatures, `Release` before `deadlineMs` with one unencumbered `ownedByPrincipal(seller)` output, `Refund` from `deadlineMs` or with seller authorization; rejecting *two escrows one payout* and *locked beneficiary output*). | General multi-escrow composition (Spec 03 §2.4), plus closed vs. local `AcceptancePolicy` soundness (Spec 01). |
| **`FM-4`** | **Deterministic rejection & fault isolation** | Lean 4 | Ph 1 | A pure total staged `step` with canonical rejection precedence: every rejection leaves the ledger state unchanged; missing content is a fault outside `step` and never a rejection code. | — |
| **`FM-5`** | **Prefix stability & mixed-domain non-interference** | TLA+ + Lean 4 | Ph 2 | *(Single-domain final-cut stability in Phase 1.)* | `collab` edits never alter `escrow` (`MixedDomainIsolation.tla`; `transition_preserves_other_domains` in Lean). Effect release reads only final state. |
| **`FM-6`** | **Checkpoint continuation equivalence** | Lean 4 | Ph 2 | — | Installing a verified Chronolog checkpoint at final cut `T` and folding the tail gives the same ledger state as replay from genesis, classified `checkpoint-trusted` / `continuation-complete`. |
| **`FM-7`** | **3-way execution equivalence** | Lean 4 + differential CI | Ph 3 | *(Lean 4 ↔ TS parity on the golden vectors in Phase 0.)* | `crates/crl-interpreter` (`crl-interpreter.wasm` on Node 24, Chromium, `workerd`) and `@chronolog-ledger/crl-ref` match Lean 4 `CRL.evalProgram` and exact cumulative cost on all golden vectors + ≥100k fuzz cases; extended `nanoda-lean4.wasm` verifies pinned semantics, the extracted AST and policy-supplied propositions. |
| **`FM-8`** | **Fork non-redemption & migration continuity** | Lean 4 | Ph 4 *(core theorem in Ph 2)* | — | An unrestricted fork (`branchId ≠ parentId`) never satisfies a parent `RedemptionAuthority` policy without a verified migration directive (Spec 03 §4.3) that carries consumed objects, consumed exports and open escrows. |

### 4.4 Explicit non-goals (deferred to `docs/candidates/`)

Everything below is excluded from Phases 0–4 and kept as candidate research in [`docs/candidates/`](../candidates/README.md) until its gate passes:

| Deferred feature | Candidate spec | Gate before reconsidering |
| :--- | :--- | :--- |
| Five parallel implementation tracks | `docs/candidates/00-ARCHITECTURE.md` | Replaced by sequential evidence-gated Phases 0–7. |
| Non-fungible tokens, generalized `DelegateCap`, allowances and allowance bonds | Spec 03 | Formal attenuation lattice (for `DelegateCap`), shared depletion/priority accounting (for bonds), and a dedicated profile activation. |
| Crash-fault (Raft-style) finality verifier | — | Its own specification, proof and qualification suite. |
| Economic PoS, native tokenomics, & automatic correlated slashing | `03-CONSENSUS-AND-CENSORSHIP.md`, `06-MAINNET-AND-DX.md` | Phase 4 fixed-committee qualification + Phase 6 economic audit. |
| EIP-1559 fee markets & state storage rent | `02-LEDGER-VM.md`, `06-MAINNET-AND-DX.md` | Phase 6 economic consensus design. |
| FOCIL (inclusion-list consensus) | `03-CONSENSUS-AND-CENSORSHIP.md` | Phase 4 + independent liveness & accountability proof under the domain's finality verifier. |
| Threshold-encrypted mempools | `03-CONSENSUS-AND-CENSORSHIP.md` | Phase 4 + separate confidential reveal/execution frontier specification. |
| Dual Lean + Rust contract compilers & synchronous reentrant VM | `01-TOTAL-CONTRACTS.md`, `02-LEDGER-VM.md` | Superseded for the core by directly interpreted `CRL`; optional Rust-to-`CRL` frontend only after Phase 4. |
| General-purpose RISC-V zkVM & three production STARK circuits | `05-PQ-ZK-LAYER.md` | Phase 5 bounded `CRL` transition benchmarks + reviewed QROM/BHT security argument. |
| Optimistic bisection fraud-proof games & erasure-coded DA sampling | `04-MESH-L2-BRIDGES.md` | Phase 4 bounded transition language + Phase 7 full public-DA rollup baseline. |
| Arbitrary cross-log asset routing & shielded privacy pools | `04-MESH-L2-BRIDGES.md`, `05-PQ-ZK-LAYER.md` | Phase 5 zero-knowledge hiding proofs + Phase 7 parent-enforced exit rules. |
| Constitutional Mainnet launch configuration | `06-MAINNET-AND-DX.md` | All gates in Phases 0–6 green + external audit. |

---

## 5. Phase 0 Golden Conformance Vectors (11 Vectors)

No wire tag, CBOR schema, preimage tag or opcode numbering in Specs `00`–`06` freezes until the Lean 4 evaluator (`formal/lean/`, `lake exe crl-oracle all-vectors`) and the TypeScript evaluators give **bit-identical** bytes, digests, outcomes and rejection codes on all **11 golden vectors** (`conformance/golden-vectors.test.ts`). Vector IDs are stable; a deleted vector's ID is not reused (`GV-03`, `GV-04`, `GV-05`, `GV-14`, `GV-15`, `GV-16`, `GV-17` are deleted). From `GV-07` on, every transition vector also compares the ledger's tables root (§2.2 of Spec 00) with the one Lean computes: after the transition, and before it where the vector names a pre-state.

| ID | Golden vector | Scenario | Required behavior (equal to the Lean oracle) |
| :--- | :--- | :--- | :--- |
| **`GV-01`** | **Principal derivation** | The fixture ML-DSA-65 public key of Alice | The 32-byte `SHA-256("chronolog/principal/v1" ‖ pubKey[1952])`. |
| **`GV-02`** | **Canonical transaction** | A transfer of Alice's 100 `TEST_USD`: a fresh 70 to Bob, a successor 30 to Alice, and an immutable receipt whose datum names `outputOrdinal` 0 | Identical `IntentBody` CBOR, `txId`, `sigPayload`, materialized `ObjectId`s and versions. |
| **`GV-06`** | **Authority cut and revocation** | The GV-07 transfer pinned to a first authority cut; then a spend of Alice's successor pinned to a later cut, where Alice's key is withdrawn | First accepted; second refused at stage 2 with `auth:unknown_principal`. Neighbours (TS only): with the key present, accepted; with Alice in the binding's `revokedPrincipals`, `auth:revoked`; naming the first cut while the binding is at the later one, `auth:authority_cut_mismatch`. |
| **`GV-07`** | **Valid transfer** | 100 `TEST_USD` of Alice's to 70 for Bob (fresh) and 30 for Alice (successor) | Accepted with the same statement fuel and tables root, `dc6c24b48f898c7b01745fa5a9caa81db06591511e26eb9c16cd7c1d6b47ddee`. |
| **`GV-08`** | **Duplicate consumption** | The same transfer again | `object:already_consumed`; the state object is unchanged and the tables root equals GV-07's. |
| **`GV-09`** | **Escrow initialization** | Funding 100 `TEST_USD` into `sharedByPredicate(escrow_v1)` with `Init` and a signed agreement (deadline 500) | Accepted; identical `txId`, escrow `ObjectId`, `agreementDigest` and tables root. |
| **`GV-10`** | **Authorized release** | `Release` at effective time 300 < 500 to an unencumbered `ownedByPrincipal(bob)` output | Accepted with one effect intention, topic `escrow.released`, payload naming Bob and amount `100`. |
| **`GV-11`** | **Two escrows, one payout** | One transition spending two 100 `TEST_USD` escrows payable to Bob, with one 100 output to Bob and one 100 output to another principal | `escrow:restricted_shape_violation`. |
| **`GV-12`** | **Locked beneficiary output** | `Release` paying into `ownedByPredicate`, the escrow's `sharedByPredicate` guard, or `immutable` | `escrow:encumbered_payout_rejected` for each. |
| **`GV-13`** | **Deadline boundary** | `Release` and `Refund` at 499, 500 and 501 with deadline 500 | 499: Release accepted, Refund `escrow:refund_unauthorized_or_early`; 500 and 501: Release `escrow:expired`, Refund accepted. |
| **`GV-18`** | **Unrelated execution root** | A `CertifiedExport` whose state proof is against a forged tables root (`domainStateRoot`), with valid `bft-qc` commit QCs over a final cut that a Chronolog finality certificate from a hostless log states (`conformance/finality-fixture.ts`) | `verifyCertifiedExport` rejects it with `export:unauthenticated_execution_root` without replay or execution QC, and also with replay. The authentic export is accepted with replay (`local-replay`) and rejected without; with an execution QC it is rejected under `POLICY_FINAL_PREFIX`, accepted under `POLICY_COMMITTEE_ATTESTED` (`committee-attested`), and rejected at weight 3 of 7 or over another executed cut. Neighbours (TS only): empty `finalCuts`, `export:invalid_claim_bundle`; a checkpoint header naming the tables root accepted, one naming another root `export:bad_opening_chain`; a prolly proof of another entry `export:bad_prolly_proof`. |

The same suite checks SHA-256 against Node's `crypto`, refuses float and non-canonical CBOR, checks `escrow_v1`'s static step bound, and runs the `[4, 1, 1, 1]` QC vector (§2.3) against the Lean oracle, plus `qc:context_mismatch` for a QC over another cut and for an input without a contract. Two suites pin Chronolog code the vectors rest on: `conformance/prolly-parity.test.ts` (the empty tables root, Node against the `chronolog:prolly` builtin, and the prolly fuel per fact, 50 for the fund and 44 for the release) and `conformance/finality-certificate.test.ts` (a replica's certificate verifies from CAS; a decided set missing an accepted fact, or a count that disagrees with its set, is refused). Two further suites compare engines on transitions: `conformance/transition-parity.test.ts` (Lean oracle, the kernel with the reference and the wasm CRL evaluator, and the reducer in Node and bundled in Chronolog's QuickJS sandbox on a hostless `LogSession`) and `conformance/arbiter-release-cap.test.ts` (an arbiter's `ReleaseCap` grant, Spec 03; Lean, reference and wasm agree on outcome and exact code).

---

## 6. Repository Layout (`/home/werg/chronolog-ledger`)

### 6.1 Upstream vs. downstream

`chronolog-ledger` is a separate repository pinned to a Chronolog revision (vendored tarball, Spec 00):

* **Upstream (`/home/werg/chronolog`):** page logs and authored order, anchor finality (`AnchorBook`, `decideDomain`, `SettlementPolicy`), canonical CBOR, ML-DSA-65, checkpoints, `chronolog/effects`, `chronolog:wasm`, the zk sequence verifier (Spec 00 §4), plus the asks and port-branch items of Spec 00 §5.
* **Downstream (`/home/werg/chronolog-ledger`):** domain declarations; the resource, capability and escrow model; the ledger CBOR profile and preimages; `CRL` and `crates/crl-interpreter`; the economic reducer program; the Universal Conservation Checker; `BilateralAgreementCore` and `CertifiedExport`; `ClaimBundle`/`AcceptancePolicy`; `bft-qc` evidence checks; the proof-verifier registry; Lean 4 / TLA+ models (`FM-1`–`FM-8`); the golden vector harness; the demos.

### 6.2 Directory layout

```text
/home/werg/chronolog-ledger/
├── README.md
├── AGENTS.md
├── package.json                        # pnpm workspace (packages/*, conformance, examples/*)
├── vendor/chronolog/                   # Pinned Chronolog tarball (chronolog-peer-session-a20f857a.tgz)
├── scripts/check-crl-wasm.sh           # Builds and checks the pinned interpreter
├── docs/
│   ├── specs/                          # Active specs 00–06
│   ├── reviews/                        # Architectural reviews
│   └── candidates/                     # Deferred Phase 5–7 research drafts
├── formal/
│   ├── lean/                           # Lean 4 project
│   │   ├── lakefile.toml               # library ChronologLedger + exe crl-oracle
│   │   ├── ChronologLedger/            # Cbor, Sha256, Prolly, Frontiers, Evidence, Resources, Conservation, CrlAst,
│   │   │                               # CrlEval, EscrowV1, EscrowLedger, SettlementQc, WeightedQuorum, Theorems
│   │   └── Oracle/                     # Main.lean, Parity.lean: `lake exe crl-oracle`
│   └── tla/                            # MixedDomainIsolation (FM-5), AnchorConsumption (weighted anchors)
├── crates/
│   └── crl-interpreter/                # Float-free #![no_std] WASM interpreter
├── packages/
│   ├── core/                           # Ledger CBOR, preimages, domain declarations and anchor
│   │                                   # finality adapters, types, ClaimBundle/AcceptancePolicy, verifyCertifiedExport,
│   │                                   # verifySettlementQC, final-cut.ts (finalCutOf, verifyFinalCuts),
│   │                                   # chronolog-canonical/ (copy, Spec 00 §2.3),
│   │                                   # chronolog-finality/finality-certificate.ts (vendored from 542bbc31, Spec 00 §3.3)
│   ├── crl-ref/                        # CRL AST and reference evaluator (ast.ts, eval.ts)
│   ├── ledger-program/                 # The economic domain's pinned reducer: kernel, reducer, state (tables tree),
│   │                                   # node-tables.ts (Node's prolly backing), escrow, bundle
│   └── runtime/                        # LedgerSession on a page log, the wasm interpreter host, witnesses,
│                                       # the proof-backend registry, the test kit
├── conformance/                        # Golden vectors, transition parity, arbiter ReleaseCap, Chronolog main
│                                       # parity, prolly parity, finality certificates, WASM parity, CRL arena,
│                                       # witnesses, Phase 5 proofs
└── examples/
    ├── escrow-demo/                    # The purchase escrow on a hostless page log
    └── committee-demo/                 # Committee anchors and Carol's offline QC check
```
