# 00 — Chronolog Integration: Sovereign Domains and Upstream Asks

**Status:** Active foundational specification (Pass 4, 2026-12-14). It states what the ledger takes from Chronolog main and what it still asks upstream.
**Target upstream:** Chronolog `main` at `a20f857a`, used through the vendored tarball `vendor/chronolog/chronolog-peer-session-a20f857a.tgz`, plus Chronolog's finality certificate from `542bbc31` (not on main), vendored whole in `packages/core/src/chronolog-finality/finality-certificate.ts`. Upstream references were checked against those revisions (checkout `~/chronolog-worktrees/batch2`).
**Design:** Chronolog `docs/SOVEREIGN_DOMAINS.md` (branch `feat/ledger-cr1-cr8`, worktree `~/chronolog-worktrees/ledger-cr`). The ledger follows it. Steps of that design that main does not have yet are listed as upstream asks in §5.
**Executable parity:** `conformance/chronolog-main-parity.test.ts` checks the ledger against the pinned revision (§4).

---

## 1. Purpose and Firm Invariants

`chronolog-ledger` is a downstream repository on top of Chronolog:

* **Path A (architecture):** Chronolog is the distributed computing runtime. Each computation declares and verifies the agreement, availability, disclosure and computational evidence it needs.
* **Path B (economic core):** a versioned capability-object / extended-UTXO resource model with transaction-level composition and a predicate-independent Universal Conservation Checker. An economic domain is an authored-order page-log domain (§3.2). Its reducer is the bundled transition kernel (`packages/ledger-program`), a pinned QuickJS module whose signed config chooses the CRL evaluator: the reference evaluator, or `crl-interpreter.wasm` through `chronolog:wasm`.
* **Path C (deployment):** a public settlement hub, built from the same certified exports and anchor finality as everything else.

Nothing is publicly launched. Breaking changes are preferred to compatibility shims, and there is one way of doing each thing. Keeping a function does not justify keeping the infrastructure it used to run on.

### Firm invariants

1. **Apps never wait for finality in normal paths.** A write is folded locally and shown at once; peers see it when it arrives. Finality is opt-in: `op.finalized()`, `app.whenFinal(domain)`, `session.queryFinal(domain, topic, input)` and `factStatus`. A ledger settlement, such as an escrow payout exported to an outsider or an offline verifier's check, is one such opt-in. Ordinary ledger flows, examples and templates do not wait. A later `late` refusal is handled as an ordinary rejection.
2. **No dependency on a trusted notary.** Finality comes from the verifier each domain declares (§3). A Tendriller page uses the host's debounced notary by default (`notaryPolicy(hostKey)`), but neither Chronolog nor the ledger depends on it.
3. **Pages are peer-to-peer on Chronolog primitives.** Facts and anchors travel over the existing peer and fact paths. The ledger adds no host-relayed data path and no settlement RPC.
4. **Chronolog code is used, not re-implemented.** Anchor finality (`AnchorBook`, `decideDomain`, `notaryPolicy`, `committeePolicy`, `SettlementPolicy`), the finality certificate, prolly trees and proofs, canonical CBOR, checkpoints and effects come from Chronolog (§3–§4). The ledger keeps its own code only for what Chronolog does not have: the resource model, CRL, claims and policies, certified exports and offline evidence checks.
5. **Pure post-quantum baseline:** ML-DSA-65 (FIPS 204), ML-KEM-768 (FIPS 203) and SHA-256. ML-DSA-65 is Chronolog's zero-import wasm module (`mldsa65.wasm`), loaded from the vendored package. SHA-256 is `@noble/hashes` 1.8.0, the dependency and version Chronolog uses. The ledger has no hand-written signature, hash or CBOR code.
6. **Tier-1 determinism:** verification, folding and proof verification give bit-identical results across Node.js, browsers and `workerd`, with no host-native addons on the verification path.
7. **Device faults never decide facts:** an unexpected interpreter response or a failed host call raises `HostFaultError` (`packages/core/src/types.ts`). It is thrown, never turned into a deterministic rejection code. Missing content during a fold is Chronolog's to handle.
8. **zk proofs are kept and developed.** Chronolog has one zk sequence verifier (`proofs/sequence/verifier`; the vendored tarball exports `sequence-verifier.wasm`). It is to be the first entry of the proof-verifier registry (§3.1), not a second proof path. No proof, witness or observation is deleted as unused.

---

## 2. Schema Ownership, Hashing and Ledger CBOR

Every canonical type has exactly one owning specification; the others import it. Wire tags freeze only after the independent Lean 4 and TypeScript evaluators pass the golden conformance vectors ([Spec 06 §5](06-COMPOSITION-AND-MINIMAL-CORE.md)).

### 2.1 Single-owner schema registry

| Owning spec | Types and schemas owned |
| :--- | :--- |
| **Spec 00** | `principalId`, the hash preimage registry (§2.2), the Strict Ledger CBOR profile (§2.3), the domain record (`OrderingLane`, `VerifierBinding`, `DomainPrivacy`, `DomainRecord`, `RegistryEntry`, `AnchorPolicy`; §3.1), the Chronolog primitives the ledger consumes (§4) and the upstream asks (§5). |
| **Spec 01** | `ClaimBundle`, `VerifiedClaim`, `ClosedVerifiedClaim`, `FinalityFaultModel`, `PolicyContext` (`ClosedPolicyContext \| LocalPolicyContext`), `AvailabilityClaim`, `AcceptancePolicy` (`ClosedAcceptancePolicy`), closed vs. local policy evaluation. |
| **Spec 02** | `InputFrontier` (`ProvisionalOverlayInput \| FinalCutInput`), `ExecutionFrontier`, `CertifiedFrontier`, `FinalCutAuthorityLink`, `CommittedAuthorityLink`, `CommittedDependencyLinks`, the ordering lanes as the ledger uses them. |
| **Spec 03** | `ResourceId`, `ResourceDescriptor`, `ObjectRef`, `OwnershipGuard`, `VersionedObject`, `CapabilityPayload`, the contents of the seven ledger tables (`ConsumedMarker`, `ExportMarker`, `SupplyRecord`), `ProposedObject`, `IntentBody`, `ProposedIdentity`, `TransitionIntent`, `EscrowDatum`, `EscrowRedeemer`, the Universal Conservation Checker and the six-stage transition kernel (`executeTransition`). |
| **Spec 04** | `CRL` AST and types, the Lean evaluator, cost semantics, the `crl-interpreter.wasm` ABI, the extended `nanoda-lean4.wasm` checker, `chronolog-proof-cert/v2`, `escrow_v1`. |
| **Spec 05** | The ledger topic's storage (`LedgerStateJson`), the layout of the seven ledger tables on one Chronolog prolly tree (keys, values, domain `chronolog-ledger/tables/v1`), the tables root as the ledger state commitment, the `TransitionWitness` (`chronolog-ledger-witness/v3`: the CAS nodes a transition reads plus its predicate programs), `verifyStep`, scaling targets. |
| **Spec 06** | `BilateralAgreementCore`, `SignedBilateralAgreement`, `CertifiedExport` (`CertifiedExportCore`, `ExportAudience`, `ExportCommitmentOpening`), the `bft-qc` evidence transcript (`CommitteeConfig`, `CommitSignable`, `ExecutionSignable`, `SettlementQC`), the Minimal Core demo, the Phase 0–7 roadmap, the 11 golden conformance vectors. |

### 2.2 Hash preimage registry

Two primitives are in use, both in `packages/core/src/ids.ts` over `@noble/hashes`: `hashDomain` and `prefixedHash`. Every ledger digest states which one it uses.

* **Framed `hashDomain(key, payload)`** = `SHA-256(uint32be(len(tag)) ‖ utf8(tag) ‖ 0x00 ‖ payload)`, the same framing as Chronolog's `domainSeparatedBytes` (`packages/canonical/src/hash.ts`). Keys: `executionFrontier` → `chronolog/execution-frontier/v1`; `inputFrontier` → `chronolog/input-frontier/v1`.
  * `inputFrontierHash` of a `FinalCutInput` hashes the 9-element array `['final-cut', logId, domainId, orderingMode, contractHash, certificateRef, {authorityCutMs, authorityRoot}, dependencies, closedEnvironment]`, where `certificateRef` is the 32 bytes of `finalityCertificateRef(certificate)` (`encodeInputFrontier`, `packages/core/src/types.ts`). The certificate enters only through its ref; cut, predecessor, decided set and count are not in the preimage. A `ProvisionalOverlayInput` is encoded as its map ([Spec 02 §2.2](02-TEMPORAL-SEMANTICS.md)).
* **The ledger tables tree.** The seven ledger tables (`objects`, `consumed`, `definitions`, `supply`, `consumed-exports`, `requests`, `receipts`) live in one order-keyed Chronolog prolly tree with domain string `chronolog-ledger/tables/v1` and Chronolog's default chunker (target 32, min 4, max 256). An entry's key is the UTF-8 string `<table>/<lowercase hex of the table key>`; its value is the UTF-8 string of the lowercase hex of the canonical CBOR value. Chronolog's prolly hashes (`chronolog-prolly-{entry,inner,node,boundary,empty}/v1`) and CAS hash (`computeCasHash`, framed under `chronolog/cas/v1`) apply unchanged; the ledger adds no tree hash of its own. The **tables root** is the 32-byte CAS hash of the tree's root header (`cas:sha256-<hex>`); the empty tree's is `c8d2a2faffac41f71f26c294b42fd997ce116a1c15dc9bcbf768baf30e05b840` (`EMPTY_TABLES_ROOT`, `packages/ledger-program/src/state.ts`). It is the ledger state commitment and the `domainStateRoot` of every `ExecutionFrontier`, witness, `LedgerStepStatement`, certified export and `ExecutionSignable` (Spec 05, Spec 06). `formal/lean/ChronologLedger/Prolly.lean` computes the same root, and `conformance/prolly-parity.test.ts` checks Node against the `chronolog:prolly` builtin.
* **ASCII-prefixed `prefixedHash(tag, ...parts)`** = `SHA-256(asciiTag ‖ parts)`. It is identical in Lean 4, Rust `no_std` and TypeScript. Every variable-length field is length-framed or self-delimiting CBOR, and the tags are prefix-free.
  * `principalId` = `SHA-256("chronolog/principal/v1" ‖ mldsa65PublicKey[1952])`. Chronolog main identifies principals by public-key hex; the port branch adds `principalIdSync` with this formula (§5.2).
  * `ResourceId`, `txId`, fresh `ObjectId`, `sigPayload`, `requestKey`, `agreementDigest`, `effectId`, `effectPayloadDigest`, `exportPayloadDigest` and `exportId` use `chronolog-ledger/{resource,tx,obj,tx-sig,request,agreement,effect,effect-payload,export-payload,export-core}/v1` (`ids.ts`, `types.ts`).
  * The ledger has no wire format or digest for a domain record: a record is a JSON binding config in the authority domain until main encodes records itself (§3.1; §5.1, ask 10). A keyed anchor policy is encoded as `["chronolog-ledger/anchor-policy/v2", sortedKeys, quorum, slackMs, intervalMs, maxFutureSkewMs]` (`encodeAnchorPolicy`) and hashed with plain SHA-256 (`anchorPolicyHash`).
  * `bft-qc` evidence uses `chronolog-ledger/committee/v1` (`committeeConfigHash`), `chronolog-ledger/qc-commit/v2` (`settlementCommitPreimage`) and `chronolog-ledger/qc-exec/v2` (`executionAttestationPreimage`) ([Spec 06 §2](06-COMPOSITION-AND-MINIMAL-CORE.md)).
  * Witnesses and proofs: `chronolog-ledger/effects/v2` (`effectsDigest`, `packages/runtime/src/witness.ts`: SHA-256 of the prefix and the ledger CBOR of `[[effectId, slot, topic, payload], …]` in kernel order, where `effectId = applicationEffectId(request, slot, 0)` and `request` is the fact's Chronolog `CommandRequestIdentity` `{logId, topic: 'application', partition, author, commandId}`; `formal/lean/ChronologLedger/Effects.lean` computes the same), `chronolog-ledger/step-input/v3` (it also commits to `effectRequestKey` = `commandRequestKey(request)`) and `chronolog-ledger/step-programs/v1` (`ledgerStepBinding`, `packages/runtime/src/proof-backend.ts`). A witness is the CBOR record `chronolog-ledger-witness/v3` (`encodeTransitionWitness`): the pre-state tables root, the CAS nodes the kernel read and the predicate programs; it has no digest of its own (Spec 05).
  * `chronolog-ledger/page-log-cut/v1` (`cutHash` in `examples/committee-demo`): a final cut as one hash, for the committee's `ExecutionSignable`.
* **Signed messages.** A required signer signs the UTF-8 bytes of the 64-character lowercase hex text of `sigPayload`, and each agreement party the hex text of `agreementDigest` (`signedMessage`, `packages/ledger-program/src/kernel.ts`), not the raw 32 bytes. The digests themselves are unchanged. This waits on an upstream fix (§5.1, ask 7). The Lean-parity fixtures sign raw digest bytes with a SHA-256 test double.
* **Chronolog-owned preimages the ledger reads** (§4): the anchor statement (`chronolog/anchor/v1`), the fact signature payload (`chronolog/fact/v1`), `computeFactId` = `SHA-256(payload ‖ signature)`, and the FIPS 204 ML-DSA context `chronolog/ML-DSA-65/v1`.
* A `CRL` program's ref (`programRef`, `packages/crl-ref/src/ast.ts`) is Chronolog's CAS node hash, framed like `hashDomain` under `chronolog/cas/v1` over the CBOR node `[encodeProgram(p), []]`, never raw content SHA-256.

### 2.3 Strict Ledger CBOR profile

Ledger canonical structures (`IntentBody`, `VersionedObject`, ledger table values, `ClaimBundle`, `CertifiedExport`, anchor policies, `CRL` ASTs) are encoded by `encodeLedgerCbor`, a closed profile on top of Chronolog's canonical CBOR encoder (`encodeCanonicalCbor`, `assertCanonicalCbor`):

* RFC 8949 deterministic CBOR: definite lengths, shortest integer heads, unique map keys in bytewise order of their encodings, and a re-encode equality check on decode. Maximum depth 32, with byte caps.
* No floats, simple values other than `false`, `true` and `null`, negative integers or tags.
* Every `U64` decodes to `bigint`. Every `U256` is `bstr(32)`, unsigned big-endian.
* `PrincipalId`, digests, `ObjectId` and `ResourceId` are `bstr(32)`. An ML-DSA-65 key is `bstr(1952)` and a signature is `bstr(3309)`. `CasRef` = `['cas', bstr(32)]`.

The vendored tarball does not export `@chronolog/canonical` (`encodeCanonicalCbor`, `assertCanonicalCbor`, `DEFAULT_DECODE_LIMITS` and the byte helpers), and its kernel CBOR decoder (`decodeKernelCbor`) turns map keys into strings, so `packages/core/src/chronolog-canonical/` holds a byte-identical copy of five canonical modules (`cbor`, `bytes`, `errors`, `perf`, `json-limits`). On every run, `conformance/chronolog-main-parity.test.ts` compares each file with `git show a20f857a:packages/canonical/src/<file>.ts` and checks that `packages/core` pins the same `@noble/hashes` version. The copy goes when the tarball exports the package (§5.1, ask 1). Prolly trees and proofs and kernel CBOR are imported from `@chronolog/peer-session`; the ledger keeps no copy of them.

---

## 3. Sovereign Domains

### 3.1 The domain record

Every domain of a log has a **domain record** in the log's `authority` domain (`packages/core/src/domains.ts`, following SOVEREIGN_DOMAINS §1 and the field shape of Chronolog's genesis v2 `DomainRecord`, ledger-cr `90c177ed`). Records are mandatory: a replica follows no domain without one (§3.2).

```ts
type OrderingLane = 'authored-order' | 'settled-sequence'

type VerifierBinding =                                       // program: chronolog/finality/<verifier>
  | { verifier: 'anchor-quorum'; policy: SettlementPolicy }  // Chronolog anchor finality; policy 'none': nothing final
  | { verifier: 'bft-qc'; committeeConfigHash: string }      // reserved: a weighted committee's QCs
  | { verifier: 'sequencer'; sequencer: string }             // reserved: one sequencer's signed batches
  | { verifier: 'optimistic'; challengeWindowMs: number; proofVerifier: string }
  | { verifier: 'external-anchor'; system: string; proofVerifier: string }
  | { verifier: 'zk-validity'; proofVerifier: string; relationId: string }

interface DomainPrivacy {
  content: 'public' | { group: string }
  authorTime: 'shown' | 'sealed'
  author: 'shown' | 'pseudonym'
  hostView: 'store-and-relay' | 'opaque'
  disclosure: { exports: 'none' | 'consented' | 'public' }
}

interface DomainRecord {
  domain: string                   // 1..256 chars, not 'authority'
  topics: readonly string[]
  isDefaultDomain: boolean
  lane: OrderingLane
  finality: VerifierBinding
  privacy: DomainPrivacy
  factFuel?: number                // per-fact fold fuel; absent: Chronolog's 1,000,000
  interpreters?: readonly string[] // names from the interpreter registry
  proofVerifiers?: readonly string[]
}

interface RegistryEntry { registry: 'interpreter' | 'proof'; name: string; ref: Bytes32; profile: string }
```

Rules:

* **Records live in the authority domain.** At `a20f857a`, which has neither genesis v2 nor the `domain_*` and `registry_entry` relations, a record is the `config` of an authority-domain binding of the reserved topic `domain-record:<domain>` in that domain, and a registry entry the `config` of a binding of `registry:<registry>:<name>` (its `ref` as hex), both to one pinned module that refuses every write (`DOMAIN_RECORD_MODULE_SOURCE`, `packages/runtime/src/ledger-session.ts`). Binding needs `bind`, which only the admin role holds, so a writer's record is refused (`AUTHORITY_UNAUTHORIZED`). `seal bind <topic>` freezes a record or entry; Chronolog then refuses any change (`AUTHORITY_SEALED`). `authorityRecordsAt(bindings, moduleRef)` reads the records and entries in force at a cut; a record topic bound to another module, or whose config names another domain, is `DECLARATION_INVALID:carrier`. `TODO(upstream: genesis v2 DomainRecord and the domain_* authority relations, ledger-cr 90c177ed; then read LogAuthorityView.finalityAt/laneAt/privacyAt)` (§5.1, ask 10).
* **Stating them.** `LedgerSession.declare(records = genesisDomainRecords(genesis), { seal, registry = [CRL_REGISTRY_ENTRY] })` writes the records and entries; the log's owner calls it right after genesis (the demo's `openPurchase` declares and seals). There is no other way to give a replica declarations: no `declarations` or `registry` option exists.
* **Consensus is chosen per domain.** External engines (a BFT cluster, a sequencer, another chain, a prover) only produce evidence. The pinned verifier the record names decides (`FINALITY_VERIFIER_PROGRAMS`, `finalityProgram`).
* **Validity.** `domainRecordProblem(r)` returns the first failing field, or null: `domain`, `topics`, `lane`, `finality` (an unknown verifier, malformed parameters, or lane and verifier that do not match), `privacy`, `factFuel`, `interpreters` and `proofVerifiers` (unique names; a verifier's `proofVerifier` must be listed). `anchor-quorum` goes with `authored-order`; the reserved batch verifiers go with `settled-sequence`. A role-based settlement policy is valid: it is compared with the genesis policy after Chronolog resolves both (`settlementPoliciesEqual`).
* **Registries.** `RegistryEntry` names an interpreter or a proof verifier by digest. The CRL interpreter's entry is `CRL_REGISTRY_ENTRY` (`registry: 'interpreter'`, `name: 'crl'`, `ref` = `CRL_INTERPRETER_SHA256`, profile `chronolog-ledger/crl/v1`). No proof-verifier entry is registered yet; Chronolog's sequence verifier (`SEQUENCE_VERIFIER_CAS_REF`, `@chronolog/peer-session/proofs`) is to be the first. Proof backends are checked through `LedgerProofBackendRegistry` ([Spec 06 §2.4](06-COMPOSITION-AND-MINIMAL-CORE.md)). A domain lists only the names it uses.
* **Fail closed.** A replica follows a domain only as its record in force states it (§3.2). Nothing in a domain whose verifier the replica does not implement is reported as final.
* **No rotation yet.** A record may be rebound until it is sealed, and an unsealed change that contradicts the genesis stops every replica; SOVEREIGN_DOMAINS §7 rotation at a governance cut is not implemented.

### 3.2 What runs at `a20f857a`

Main has no `settled-sequence` lane and no pluggable verifier interface (§5.1, ask 5). The ledger runs as follows (`packages/runtime/src/ledger-session.ts`, `packages/ledger-program`):

* **Every domain folds in authored order under `decideDomain`.** `createLedgerLog` builds a page log whose ledger domain (default `escrow`) holds the `ledger` and `effects` topics, plus any other authored-order domains. `LedgerSession` is a replica over a hostless `LogSession`; replicas sync peer to peer (`reconcilePeerSessions`).
* **The economic reducer is a pinned page-log program.** `bundleLedgerReducer` bundles the transition kernel (`kernel.ts`, `reducer.ts`, `state.ts`, `crl-call.ts`, `escrow.ts`) into one deterministic ES module; `LedgerSession.bind` binds it to the `ledger` topic with a signed `LedgerProgramConfig` (`chronolog-ledger-program/v1`: `crl`, `predicates`, `logId`, `domainId`, `authorityCutMs`, `maxFuel`, `revokedPrincipals`, `revokedCaps`, `caps`). Chronolog's fold runs it per fact, in authored order. The topic state is small JSON, `{format: 'chronolog-ledger-state/v2', tables: 'cas:sha256-<hex>', intentions}`: the tables root (§2.2) and the effect intentions `chronolog/effects` reads. The reducer reads and writes the tables through `chronolog:prolly`; Node code (kernel, witnesses, Lean parity) uses `@chronolog/peer-session` prolly over a CAS (`prollyTablesBackend`, `node-tables.ts`), and both give byte-identical roots. The prolly calls of a fact cost 50 fuel for the escrow fund and 44 for the release, against the fact's 1,000,000 (`conformance/prolly-parity.test.ts`). A binding's genesis entries sit in the state's `pending` map until the first accepted transition writes them into the tree, so a replica needs no genesis nodes in its CAS (§5.1, ask 3). One commitment chain runs from the checkpoint `stateRoot` through the topic state and the tables root to each entry. The ledger has no fold engine, fact log or checkpoint format of its own.
* **Predicates.** The signed `predicates: 'reference' | 'wasm'` chooses the CRL evaluator: `@chronolog-ledger/crl-ref` inside the reducer, or the pinned interpreter through `chronolog:wasm` `invokeJson` (`eval_crl_json`). Both agree with the Lean model on outcome and statement fuel (`conformance/transition-parity.test.ts`). `LedgerSession.config()` binds `'reference'`. The page-log fold meters under the kernel's `DEFAULT_COST_SCHEDULE` (`wasmOps` weight 1), so each wasm instruction costs one fuel, not the 10,000 instructions per fuel `WasmSandbox` uses without a schedule. A fact has 1,000,000 fuel, and the escrow predicates on the pinned interpreter (`CRL_INTERPRETER_SHA256` = `f4cb3a9fbbe76b8710b6739cdf167742418b04ef5d6143216d1bd048a0a9372c`) take 2,456,702 (`Init`), 2,384,376 (`Release`) and 2,369,796 (`Refund`) instructions (`conformance/transition-parity.test.ts`). A probe binding `predicates: 'wasm'` refused GV-09's funding with `vm:fuel_exhausted: budget 1000000 exceeded` (§5.1, ask 6).
* **Payouts in the same fact.** A transition that pays out writes an effect intention under `ctx.effectId` in the ledger state. `LedgerSession.submit` simulates the transition and adds one `effects` `release` part per new intention to the same fact. The closed `chronolog/effects` program refuses a release whose intention or payload digest does not match, which refuses the whole fact. `finalRelease(effectId)` reads the release at the final cut (§5.1, ask 9).
* **Results are authoritative through `queryFinal` and `factStatus`.** `submit` returns the provisional outcome (`accepted` or the reducer's refusal code). `status(factId)` is `factStatus`; `readFinal()` is `queryFinal(domain, 'ledger', null)`, which returns `{kind: 'final', value, binding, cut}` once the domain's final cut covers the query, or `{kind: 'pending', reason}`. A provisional result may later be refused (`late`).
* **Records are checked against the page-log genesis, fail closed.** `submit`, `read`, `objects`, `object`, `outcome` and `provisionalRelease` refuse unless the records and entries in the replica's authority view state every genesis domain as the replica can follow it (`declarationRefusal`); the target of `installLedgerCheckpoint` must have them in force at the claim's cut. Codes: `DOMAIN_UNDECLARED:<domain>` (no authority view or no record), `DECLARATION_DUPLICATE:<domain>`, `DECLARATION_INVALID:<field>` (from `domainRecordProblem`, `carrier`, or `unregistered` for a named interpreter without an entry in force), `FINALITY_VERIFIER_UNSUPPORTED:<verifier>` (anything but `anchor-quorum`), `LANE_UNSUPPORTED:<domain>` (anything but `authored-order`), `DECLARATION_MISMATCH:<domain>` (topics, default domain, settlement, privacy or fact fuel differ from what Chronolog applies), `INTERPRETER_UNSUPPORTED` (the ledger domain's interpreter entry is not the interpreter this replica runs). `status`, `readFinal`, `finalRelease` and `exportCheckpoint` also need the records in force at the domain's final cut: a cut no record covers is not final for the replica (`readFinal` is `{kind: 'pending', reason: 'undeclared-at-cut'}`, `finalRelease` and `exportCheckpoint` are null, `status` stays `provisional`), and a record at the cut that contradicts the genesis throws its refusal.
* **Checkpoints** are Chronolog's `chronolog-log-checkpoint/v2` (`LedgerSession.exportCheckpoint`). `installLedgerCheckpoint` has an owner or admin sign the claim (`signCheckpointClaim`), hands the target the authority domain's facts and anchors, and installs the bundle with `installCheckpoints`. At `a20f857a` that call needs a host session, so the target opens with an in-process `LogService` that holds and relays nothing (`openCheckpointReplica`; §5.1, ask 2). Installing a checkpoint records no `checkpoint-trusted` evidence yet.
* **`bft-qc` is evidence only.** A weighted committee's `SettlementQC` can be checked offline (`verifySettlementQC`; `examples/committee-demo`, [Spec 06 §2–§3](06-COMPOSITION-AND-MINIMAL-CORE.md)). It never feeds the fold. When upstream ships the `settled-sequence` lane, a domain can bind `bft-qc` as its verifier.

### 3.3 Anchor finality

The `anchor-quorum` verifier is Chronolog's anchor finality, used directly from the vendored package:

* **Statements.** Each signer publishes hash-chained `AnchorStatement`s per domain. `AnchorBook` holds them and detects equivocation.
* **Decision.** `decideDomain` accepts a fact once at least `q` signers list it. It refuses the fact once `n − q + 1` signers fail to list it by their first statement dated at or after `authorTime + slackMs`. The final cut stops before the first undecided fact. A decision never changes and a refused fact stays refused, but main's cut can move back: a listing of a fact id the replica does not hold blocks the cut, even for a refused fact, until the replica fetches it (`formal/tla/AnchorConsumption.tla`). A consumer must ratchet its cut to the maximum of its last cut and the new one; this finding went to Chronolog main for batch5. `decideAnchorFinality` returns the raw cut and does not ratchet. `refusalOf(factId)` reports `{code: 'late'}`.
* **Policy.** `SettlementPolicy = 'none' | {signers: {roles?, keys?}, quorum?, slackMs?, intervalMs?, maxFutureSkewMs?}`, built with `notaryPolicy(key)` or `committeePolicy(keys, quorum)`. The genesis default is owners and admins, a majority, and a 10-minute slack. Quorums count signers. Weighted signers are Chronolog `CR-7` and not on main (§5.2).
* **Offline use.** A ledger verifier that has no authority state needs signers given by key. `AnchorPolicy` is a `SettlementPolicy` with `signers.keys` and no roles (`anchorPolicyProblem`). `decideAnchorFinality({logId, domain, policy, statements, facts})` feeds the statements to `AnchorBook` and calls `decideDomain` with that fixed roster; it returns the decisions, `finalThroughMs`, the accepted `finalFacts` in authored order and each signer's tip. It fails with `anchor:policy_invalid`, `anchor:unknown_signer` (a statement from a non-signer) or `anchor:invalid` (a statement the book rejects). `anchorPolicyHash` digests the policy. No ledger code builds an `anchor-quorum` `FinalityFaultModel`.
* **Finality certificates.** A `FinalCutInput` carries Chronolog's `chronolog-finality-certificate/v1` for the domain's cut (`packages/core/src/chronolog-finality/finality-certificate.ts`, vendored from `542bbc31`). `finalCutOf` derives the cut, statement hash, predecessor, accepted-set root, count and authority certificate ref from it; `verifyFinalCuts` runs Chronolog's `verifyFinalityCertificate` over the CAS holding the certificate's genesis, facts and evidence and returns each verified cut with its log id and authority cut (`packages/core/src/final-cut.ts`). Only the authored-order lane is a final cut (`final-cut:lane`).
* **Effective time.** A transaction's effective time is its fact's signed `authorTime`. Anchor finality bounds it: a fact authored more than `slackMs` before the signers list it is refused as `late`, and one dated more than `maxFutureSkewMs` ahead is held. A time-bound predicate such as an escrow deadline is exact on the authored clock, and the author's clock is trusted only to within `slackMs`. Contracts choose their deadlines with that margin.
* **Authority.** Chronolog reads its own authority state (roles, bindings) at the fact's authored time from the authority domain, and the authority domain's final cut caps every other domain's cut. The ledger's own authority is the signed binding config: the `authorityCutMs` intents must name (the authority domain's final cut, in author-time ms; a mismatch is `auth:authority_cut_mismatch`), revoked principals and capabilities, and scope capabilities (`caps`). Changing it is a rebind. Signer keys travel with each transition and prove themselves (a principal id is the hash of its key).

---

## 4. Chronolog Main Primitives the Ledger Consumes

| Primitive | Chronolog main (`a20f857a`) | Ledger use | Parity check |
| :--- | :--- | :--- | :--- |
| **Page fact** | `UnsignedFact` (`kernel/src/codec.ts`): record version `v: 1`, an ML-DSA-65 `author` key, a signed `authorTime`, `target` and `label`. Signed over `chronolog/fact/v1 ‖ payload`; `factId` = `SHA-256(payload ‖ signature)`. | A ledger fact carries one `TransitionIntent` as a command part. Its `factId` and `authorTime` are Chronolog's. | — |
| **Authored order** | `compareAuthored`: `authorTime`, then `factId` (`peer-session/src/log-entries.ts`). Every domain uses it, the authority domain included. | The reducer sees facts in Chronolog's order; the ledger has no TS ordering code. Lean models the key (`authoredOrder`, `Frontiers.lean`). | — |
| **Anchor finality** | `AnchorStatement`, `AnchorBook`, `decideDomain`, `quorumOf`, `notaryPolicy`, `committeePolicy`, `resolveSettlement`, `settlementPolicyProblem`, `signAnchorStatement`, `verifyAnchorStatement` (`peer-session/src/log-anchors.ts`). | Imported, partly re-exported, and called directly by `packages/core/src/domains.ts` (§3.3). | — |
| **Finality certificate** | `chronolog-finality-certificate/v1` at `542bbc31` (not on main): codec, decided and held sets, `verifyFinalityCertificate`, `createFinalityCertificate`, `certifyDomain`. | Vendored whole in `packages/core/src/chronolog-finality/` (only the imports and `settlementOf` are the ledger's); the certificate of a `FinalCutInput`, checked by `verifyFinalCuts` (§3.3). | byte-identical to `542bbc31` from line 31 on, modulo imports; every dependency unchanged between `a20f857a` and `542bbc31` |
| **Late refusal** | `refusalOf(factId)` → `{domain, code: 'late', reason: 'authored before a closed window'}`. | `LedgerSession.refusal(factId)`. A refused ledger fact is an ordinary rejection of the provisional transaction. | — |
| **Opt-in finality** | `LogOperation.finalized()`, `LogApplicationSession.whenFinal(domain)` and `.finality(domain)`, `LogSession.queryFinal(domain, topic, input)`, `factStatus`. | `LedgerSession.status`, `readFinal`, `finalRelease`; called only where a reader opts in (§1 invariant 1). | — |
| **Canonical CBOR** | `@chronolog/canonical` `encodeCanonicalCbor`, `assertCanonicalCbor`, `DEFAULT_DECODE_LIMITS`. | Under `encodeLedgerCbor` (§2.3). | byte-identical copy of five source files; same `@noble/hashes` version |
| **Prolly** | `@chronolog/prolly` through `@chronolog/peer-session` (`createEmptyProllyTreeSync`, `mutateProllyTreeSync`, `getProllyEntrySync`, `rangeProllyEntriesSync`, `proveProllyLookup`, `verifyProllyProof`, `ProllyProof`); the `chronolog:prolly` reducer builtin. | The ledger tables tree (§2.2) and export openings (Spec 06 §1). | `conformance/prolly-parity.test.ts`: Node and builtin roots equal; empty root pinned |
| **ML-DSA-65** | `signMLDSA65Sync`, `verifyMLDSA65Sync`, `mldsa65PublicKeyFromSeedSync`, backed by the embedded `mldsa65.wasm`. | Loaded from the vendored package. Ledger tests sign with real ML-DSA-65 keys; only the Lean-parity fixtures use a labelled SHA-256 double, because the Lean oracle has no ML-DSA. | vendored `mldsa65.wasm` digest and provenance; 12 signatures checked 144 ways against the source module |
| **WASM instrumentation** | `instrumentWasmModule(bytes, {memoryMaxBytes, …})` adds fuel and depth globals and canonicalizes NaNs. It accepts float modules and declares an unused `f32` and `f64` scratch local in every function. | The ledger keeps its own float gate (`assertFloatFreeWasm`) in front of `crl_interpreter.wasm` until `forbidFloats` lands (§5.2). | results byte for byte, fuel trap, divergence pinned |
| **zk** | One sequence verifier (`chronolog_zk_verify(receipt, journal)`), journal formats `chronolog-sequence-*/v1`, `chronolog-page-*/v1`, `chronolog-wasi-process-run/v2`. | To be the first entry of the proof-verifier registry (§3.1); not yet registered. | — |
| **Checkpoint** | `chronolog-log-checkpoint/v2`: a final fold through `throughMs`; `signCheckpointClaim`, `installCheckpoints`. | `exportCheckpoint`, `installLedgerCheckpoint` (§3.2); the committee demo's execution QC signs its state root. | — |
| **Effects** | The closed `chronolog/effects` program (`EFFECTS_PROGRAM_REF`, `effectPayloadDigest`); `createSessionEffects` releases effects at finality. | Escrow payouts, released in the same fact (§3.2). `createSessionEffects` itself needs a host session (§5.1, ask 9). | — |

Not on main and not to be reintroduced: `ApplicationSpace`, `LogApplicationSpace`, `NotaryCut` / `VerifiedNotaryCut`, settlement RPCs, receipt-time order.

---

## 5. Upstream Asks

### 5.1 Open asks

1. **Canonical exports.** The vendored tarball should export `@chronolog/canonical` (CBOR, bytes, errors), so the ledger can drop its byte-identical copy (§2.3). Prolly and kernel CBOR are already exported and imported; no prolly ask remains.
2. **Hostless `installCheckpoints` and `bindTopic`.** A replica without a host session (an offline verifier, a worker, a test) should be able to install a checkpoint and bind a topic to a pinned program. Today `openCheckpointReplica` passes an in-process `LogService` that holds and relays nothing (§3.2).
3. **Peer CAS fetch.** Program bytes and state nodes a replica lacks should be fetched from peers over the existing fact paths, not from a host. Today `LedgerSession.open` and `putModule` seed every replica's CAS, and a ledger binding carries its genesis entries in the state's `pending` map instead of as a tables root (`state.ts`).
4. **A byte-ABI wasm invoke that reports traps by kind.** `chronolog:wasm` should call an exported function with input bytes and return output bytes, metered, and say whether a trap was the module's own (arena exhaustion) or Chronolog's fuel or stack limit. The reducer could then call `eval_crl` and read `arena_status` instead of `eval_crl_json` over hex (`crl-call.ts`).
5. **The `settled-sequence` lane and the verifier interface** (SOVEREIGN_DOMAINS steps 3 and 6): the verifier runtime with its invariant guard and counters, `anchor-quorum` as a pinned program with `decideDomain` as its jet, then the `settled-sequence` lane with the `sequencer`, `crash-quorum` and `bft-qc` verifiers. Until then, a declaration with `lane: 'settled-sequence'` or another batch verifier cannot be followed (§3.2).
6. **A page-log fact fuel budget that admits a CRL wasm call.** A fact's fuel is 1,000,000 (`log-session.ts` `fuelBudget`), and under `DEFAULT_COST_SCHEDULE` (`wasmOps` weight 1) each wasm instruction costs one fuel; the escrow predicates take 2,456,702 to 2,369,796 instructions (§3.2). The page-log fold should charge at the sandbox's 10,000 instructions per fuel, or the budget should be set per domain. Until then the ledger binds `predicates: 'reference'` (`reducer.ts`). The ledger's own prolly calls (50 and 44 fuel per fact) do not need this.
7. **`chronolog:crypto` `verifyMLDSA65` over `Uint8Array` messages.** QuickJS's dump turns a `Uint8Array` into an object, so signers sign the hex text of each digest (§2.2). Once fixed, the ledger signs raw digest bytes again, a deliberate preimage change (`kernel.ts` `signedMessage`).
8. **A nested `ctx.query` with the caller's QuickJS stack budget.** The effects program's `ctx.query` loads the ledger module on an 8 KiB stack, too small for the kernel's initialisers, so `bundle.ts` wraps the kernel in a lazily run IIFE. Once fixed, the kernel bundles as an ordinary ES module.
9. **`createSessionEffects` over a hostless `LogSession`.** `LedgerSession.finalRelease` repeats its read (`queryFinal` on the `effects` topic); it should return Chronolog's `VerifiedEffectRelease` instead.
10. **Genesis v2 domain records and the `domain_*` / `registry_entry` authority relations on main** (ledger-cr `90c177ed`). The ledger carries records and registry entries as configs of sealable admin bindings to a read-only module (§3.1); once main has the relations, it reads `LogAuthorityView.finalityAt`, `laneAt` and `privacyAt` and the registry instead, and deletes the carrier.
11. **A shared authority model.** Escrow roles such as `escrow.arbiter` should come from Chronolog roles and `ctx.can`, so the reducer derives the scope capabilities CRL sees (`ctxCaps`) from authority state instead of the binding config's `caps` (`reducer.ts`).
12. **The finality certificate on main.** `chronolog-finality-certificate/v1` (`542bbc31`) should land on main and be exported from `@chronolog/peer-session`, so the ledger imports it and deletes `packages/core/src/chronolog-finality/` (`TODO(upstream: finality certificate on main …)`). `FinalCutInput` asks nothing else of main: it carries the certificate and derives every other value from it (`finalCutOf`).

### 5.2 On the port branch, not yet on main

These are planned in Chronolog `docs/LEDGER_PORT.md` on `feat/ledger-cr1-cr8`. The ledger uses each one once it is on main:

| Item | Content | Ledger use |
| :--- | :--- | :--- |
| `CR-2` | Each domain commits a canonical `DomainHeader` → `domainStateRoot`. Mutating domain A never changes `domainStateRoot(B)`. | Not used: the ledger's commitment is its tables root, inside its topic state, under the checkpoint `stateRoot` (§2.2). |
| `CR-3` | `principalIdSync` (§2.2); typed CBOR `['cas', bstr(32)]` links in `prollyValueLinks`; `ProllyMissingNodeError` (`kind: node \| value`); one principal-keyed author register; `chronolog-checkpoint/v3`, whose header commits `domainStateRoot`, both frontier hashes and the withdrawal count at the cut. | `principalIdSync` only. The ledger needs no `chronolog-checkpoint/v3`: its chain runs through `chronolog-log-checkpoint/v2`'s `stateRoot`, and a node missing from a witness is `WITNESS_INCOMPLETE` (Spec 05). |
| `CR-5` | Reduced per-domain evidence, `view.evidenceForDomain(domain)`: ordering (`provisional`, `final`, `refused`), computation (`local-replay`, `checkpoint-trusted`) and availability (`history-complete`, `checkpoint`). It reports the same decisions as `factStatus`, `whenFinal`, `queryFinal` and `op.finalized()`. | Spec 01 §4. The portable `ClaimBundle` / `AcceptancePolicy` framework stays ledger-owned. |
| `CR-6` | `forbidFloats` in instrumentation; `nanoda-lean4.wasm` extended to check the semantic environment hash, required propositions and an axiom allowlist (`chronolog-proof-cert/v2`) with a reproducible build; the interpreter registry. | Spec 04 §3–§4. The parity suite flips the pinned float divergence into an equality check. |
| `CR-7` | Weighted anchors: `committeePolicy` with `{key, weight}` signers; accept at listed weight ≥ `q`. The refusal rule must be: refuse once vetoing weight exceeds `W − q + f`; with `f > 0`, "exceeds `W − q`" lets one equivocating signer make two replicas decide differently (`formal/tla/AnchorConsumption.tla`, finding sent to Chronolog main for batch5). Under `2q > W + f` any two quorums of a decision then meet in an honest signer. `AnchorFinality.tla` gains the `[4,1,1,1]` case. | `FinalityFaultModel.quorumWeight` / `totalWeight` become weights instead of signer counts (Spec 01). |
| `CR-8` | The proof-verifier registry in `@chronolog/verify`: descriptors `(backendId, relationId, verifierDigest, imageDigest, soundnessModel)`, first entry the sequence verifier. An unregistered or mismatched backend is refused. | `LedgerProofBackendRegistry` becomes a thin adapter over it (Spec 06 §2.4). |

---

## 6. Owner Decisions and Open Questions

Decided (2026-12-14):

1. Consensus, privacy and registries are chosen per domain and declared in the authority domain (§3.1).
2. The ledger uses Chronolog's anchor finality, CBOR, checkpoints and effects directly. It keeps no fact log, fold engine, checkpoint format, settlement batch, settlement tracker, epoch rollover, committee driver, settlement RPC, or hand-written signature, hash or CBOR code.
3. The proof-verifier registry, the interpreter registry, validity proofs and witnesses are kept.
4. Until upstream ships the `settled-sequence` lane, every domain folds in authored order and `bft-qc` is offline evidence only (§3.2).
5. **One state commitment (O1, landed in `e904b01`; Lean `f8f81ef`).** The ledger tables live on one Chronolog prolly tree and the tables root is the ledger state commitment (§2.2). The topic state is `{format: 'chronolog-ledger-state/v2', tables, pending?, intentions}`. An export opening is a Chronolog `ProllyProof` of `objects/<hex stateKey>` under `domainStateRoot`; a witness (`chronolog-ledger-witness/v3`) is the CAS nodes the kernel read. The ledger keeps no table commitment, topic-state digest or domain header of its own.
6. **Cuts and times, not heights (O2, landed in `78f8485`; Lean `8cfa5d5`).** Page logs have cuts and times. Every ledger field that counted heights is a cut or a time in author-time ms: `authorityCutMs` (intents, agreements, binding config, `FinalCutAuthorityLink`, `CommittedAuthorityLink`, `ClaimSubject`), `validFromMs` / `validUntilMs` and `TemporalBound {validFromMs, expiresAtMs, expiresAtAuthorityCutMs}` (inclusive, against the fact's `effectiveTimeMs`; the authority-cut bound against the intent's `authorityCutMs`), `RevocationAnchor.minAuthorityCutMs`, `ConsumedMarker {txId, factId, authorTimeMs}`, `ExportMarker.consumedAtMs`. One `FinalCutInput {kind: 'final-cut', logId, domainId, orderingMode, contractHash, certificate, authorityLink: {authorityCutMs, authorityRoot}, dependencies, closedEnvironment}` is the one final input; its cut (`finalThroughMs`), statement hash, predecessor, input commitment and fact count are derived from the Chronolog finality certificate (`finalCutOf`), never stored. Heights, epochs and batch indices are gone from ledger types.

Open:

1. CRL AST quotation in the Lean checker: now, or after the interpreter? Recommended: later.
2. How a domain rotates its record (SOVEREIGN_DOMAINS §7) once rotation lands upstream.
