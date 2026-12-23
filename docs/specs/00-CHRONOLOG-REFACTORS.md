# 00 — Chronolog Integration: Sovereign Domains and Upstream Asks

**Status:** Active foundational specification (Pass 5, 2026-12-22). It states what the ledger takes from Chronolog and what it still asks upstream.
**Target upstream:** `@chronolog/peer-session` **0.3.3** from npm (Chronolog `5c2ba645`). The ledger vendors nothing.
**Design:** Chronolog `docs/SOVEREIGN_DOMAINS.md` and `docs/FINALITY.md`. Steps of that design Chronolog does not run yet are upstream asks in §5.
**Executable parity:** `conformance/chronolog-package.test.ts` checks the installed package (§4).

---

## 1. Purpose and Firm Invariants

`chronolog-ledger` is a downstream repository on top of Chronolog:

* **Path A (architecture):** Chronolog is the distributed computing runtime. Each computation declares and verifies the agreement, availability, disclosure and computational evidence it needs.
* **Path B (economic core):** a versioned capability-object / extended-UTXO resource model with transaction-level composition and a predicate-independent Universal Conservation Checker. An economic domain is an authored-order page-log domain (§3.2). Its reducer is the bundled transition kernel (`packages/ledger-program`), a pinned QuickJS module whose signed config chooses the CRL evaluator: the reference evaluator, or `crl-interpreter.wasm` through `chronolog:wasm`.
* **Path C (deployment):** a public settlement hub, built from the same imports and anchor finality as everything else.

Nothing is publicly launched. Breaking changes are preferred to compatibility shims, and there is one way of doing each thing. Keeping a function does not justify keeping the infrastructure it used to run on.

### Firm invariants

1. **Apps never wait for finality in normal paths.** A write is folded locally and shown at once; peers see it when it arrives. Finality is opt-in: `op.finalized()`, `app.whenFinal(domain)`, `session.queryFinal(domain, topic, input)` and `factStatus`. A ledger settlement, such as an escrow payout exported to an outsider or an offline verifier's check, is one such opt-in. Ordinary ledger flows, examples and templates do not wait. A later `late` refusal is handled as an ordinary rejection.
2. **No dependency on a trusted notary.** Finality comes from the verifier each domain declares (§3). A Tendriller page uses the host's debounced notary by default (`notaryPolicy(hostKey)`), but neither Chronolog nor the ledger depends on it.
3. **Pages are peer-to-peer on Chronolog primitives.** Facts and anchors travel over the existing peer and fact paths. The ledger adds no host-relayed data path and no settlement RPC.
4. **Chronolog code is used, not re-implemented.** Anchor finality (`AnchorBook`, `decideDomain`, `notaryPolicy`, `committeePolicy`, `SettlementPolicy`), the finality certificate, prolly trees and proofs, canonical CBOR, checkpoints and effects come from Chronolog (§3–§4). The ledger keeps its own code only for what Chronolog does not have: the resource model, CRL, claims and policies, imports between ledgers and offline evidence checks.
5. **Pure post-quantum baseline:** ML-DSA-65 (FIPS 204), ML-KEM-768 (FIPS 203) and SHA-256. ML-DSA-65 is Chronolog's zero-import wasm module (`mldsa65.wasm`), loaded from Chronolog's package. SHA-256 is the one that package exports. The ledger has no hand-written signature, hash or CBOR code.
6. **Tier-1 determinism:** verification, folding and proof verification give bit-identical results across Node.js, browsers and `workerd`, with no host-native addons on the verification path.
7. **Device faults never decide facts:** an unexpected interpreter response or a failed host call raises `HostFaultError` (`packages/core/src/types.ts`). It is thrown, never turned into a deterministic rejection code. Missing content during a fold is Chronolog's to handle.
8. **zk proofs are kept and developed.** Chronolog has one zk sequence verifier (`proofs/sequence/verifier`; the package exports `sequence-verifier.wasm`). It is to be the first entry of the proof-verifier registry (§3.1), not a second proof path. No proof, witness or observation is deleted as unused.

---

## 2. Schema Ownership, Hashing and Ledger CBOR

Every canonical type has exactly one owning specification; the others import it. Wire tags freeze only after the independent Lean 4 and TypeScript evaluators pass the golden conformance vectors ([Spec 06 §5](06-COMPOSITION-AND-MINIMAL-CORE.md)).

### 2.1 Single-owner schema registry

| Owning spec | Types and schemas owned |
| :--- | :--- |
| **Spec 00** | `principalId`, the hash preimage registry (§2.2), the Strict Ledger CBOR profile (§2.3), the ledger's registration and `AnchorPolicy` (§3; the domain record is Chronolog's), the Chronolog primitives the ledger consumes (§4) and the upstream asks (§5). |
| **Spec 01** | `ClaimBundle`, `VerifiedClaim`, `ClosedVerifiedClaim`, `FinalityFaultModel`, `PolicyContext` (`ClosedPolicyContext \| LocalPolicyContext`), `AvailabilityClaim`, `AcceptancePolicy` (`ClosedAcceptancePolicy`), closed vs. local policy evaluation. |
| **Spec 02** | `InputFrontier` (`ProvisionalOverlayInput \| FinalCutInput`), `ExecutionFrontier`, `CertifiedFrontier`, `FinalCutAuthorityLink`, `CommittedAuthorityLink`, `CommittedDependencyLinks`, the ordering lanes as the ledger uses them. |
| **Spec 03** | `ResourceId`, `ResourceDescriptor`, `ResourceEntry`, `ObjectRef`, `OwnershipGuard`, `VersionedObject`, `Capability`, `GrantRecord`, `StatementCore`, `SignedStatement`, the contents of the twelve ledger tables, `ProposedObject`, `IntentBody`, `TransitionIntent`, the consumption effect, the conservation checker and the six-stage kernel (`executeTransition`). |
| **Spec 04** | `CRL` AST and types, the context predicates see, the Lean evaluator, cost semantics, the `crl-interpreter.wasm` ABI, the extended `nanoda-lean4.wasm` checker, `chronolog-proof-cert/v2`. |
| **Spec 05** | The ledger topic's storage (`LedgerStateJson`), the layout of the twelve ledger tables on one Chronolog prolly tree (keys, values, domain `chronolog-ledger/tables/v1`), the tables root as the ledger state commitment, the `LedgerWitness` (`chronolog-ledger-witness/v4`: the CAS nodes some reads touch), `verifyStep`, scaling targets. |
| **Spec 06** | `CertifiedExport` (`CertifiedExportCore`, `ExportAudience`, `ExportCommitmentOpening`), `LedgerImport` and `ImportSource`, the `bft-qc` evidence transcript (`CommitteeConfig`, `CommitSignable`, `ExecutionSignable`, `SettlementQC`), the Minimal Core demo, the Phase 0–7 roadmap, the 11 golden conformance vectors. |

### 2.2 Hash preimage registry

Two primitives are in use, both in `packages/core/src/ids.ts` over Chronolog's SHA-256: `hashDomain` and `prefixedHash`. Every ledger digest states which one it uses.

* **Framed `hashDomain(key, payload)`** = `SHA-256(uint32be(len(tag)) ‖ utf8(tag) ‖ 0x00 ‖ payload)`, the same framing as Chronolog's `domainSeparatedBytes` (`packages/canonical/src/hash.ts`). Keys: `executionFrontier` → `chronolog/execution-frontier/v1`; `inputFrontier` → `chronolog/input-frontier/v1`.
  * `inputFrontierHash` of a `FinalCutInput` hashes the 9-element array `['final-cut', logId, domainId, orderingMode, contractHash, certificateRef, {authorityCutMs, authorityRoot}, dependencies, closedEnvironment]`, where `certificateRef` is the 32 bytes of `finalityCertificateRef(certificate)` (`encodeInputFrontier`, `packages/core/src/types.ts`). The certificate enters only through its ref; cut, predecessor, decided set and count are not in the preimage. A `ProvisionalOverlayInput` is encoded as its map ([Spec 02 §2.2](02-TEMPORAL-SEMANTICS.md)).
* **The ledger tables tree.** The twelve ledger tables (Spec 03 §1.3) live in one order-keyed Chronolog prolly tree with domain string `chronolog-ledger/tables/v1` and Chronolog's default chunker (target 32, min 4, max 256). An entry's key is the UTF-8 string `<table>/<lowercase hex of the table key>`; its value is the UTF-8 string of the lowercase hex of the canonical CBOR value. Chronolog's prolly hashes (`chronolog-prolly-{entry,inner,node,boundary,empty}/v1`) and CAS hash (`computeCasHash`, framed under `chronolog/cas/v1`) apply unchanged; the ledger adds no tree hash of its own. The **tables root** is the 32-byte CAS hash of the tree's root header (`cas:sha256-<hex>`); the empty tree's is `c8d2a2faffac41f71f26c294b42fd997ce116a1c15dc9bcbf768baf30e05b840` (`EMPTY_TABLES_ROOT`, `packages/ledger-program/src/state.ts`). It is the ledger state commitment and the `domainStateRoot` of every `ExecutionFrontier`, witness, `LedgerStepStatement`, certified export and `ExecutionSignable` (Spec 05, Spec 06). `formal/lean/ChronologLedger/Prolly.lean` computes the same root, and `conformance/prolly-parity.test.ts` checks Node against the `chronolog:prolly` builtin.
* **ASCII-prefixed `prefixedHash(tag, ...parts)`** = `SHA-256(asciiTag ‖ parts)`. It is identical in Lean 4, Rust `no_std` and TypeScript. Every variable-length field is length-framed or self-delimiting CBOR, and the tags are prefix-free.
  * `principalId` = `SHA-256("chronolog/principal/v1" ‖ mldsa65PublicKey[1952])`. Chronolog main identifies principals by public-key hex; the port branch adds `principalIdSync` with this formula (§5.2).
  * `objectPrincipal`, the owner of an object's accounts (Spec 03 §1.3), = `SHA-256` of the Strict Ledger CBOR map `{ "chronolog-ledger/object-principal/v1": objectId }`. It is a map, so that a predicate can compute it. Its first byte is none a tag starts with, so no key has this id.
  * `txId` uses `chronolog-ledger/tx/v2`. `ResourceId`, fresh `ObjectId`, `sigPayload`, `requestKey`, a statement's `typeId` and digest, `exportPayloadDigest` and `exportId` use `chronolog-ledger/{resource,obj,tx-sig,request,statement-type,statement,export-payload,export-core}/v1` (`ids.ts`, `transition.ts`, `types.ts`). `importId` and `objectPrincipal` are the SHA-256 of a one-entry map whose key is the tag (`chronolog-ledger/import/v2` for the first), so that a predicate can compute them (Spec 06 §1.4).
  * Domain records and registry entries are Chronolog's (§3.1); the ledger has no format for either. A keyed anchor policy is encoded as `["chronolog-ledger/anchor-policy/v2", sortedKeys, quorum, slackMs, intervalMs, maxFutureSkewMs]` (`encodeAnchorPolicy`) and hashed with plain SHA-256 (`anchorPolicyHash`).
  * `bft-qc` evidence uses `chronolog-ledger/committee/v2` (`committeeConfigHash`), `chronolog-ledger/qc-commit/v2` (`settlementCommitPreimage`) and `chronolog-ledger/qc-exec/v2` (`executionAttestationPreimage`) ([Spec 06 §2](06-COMPOSITION-AND-MINIMAL-CORE.md)).
  * Witnesses and proofs: `chronolog-ledger/effects/v3` (`effectsDigest`, `packages/runtime/src/witness.ts`: SHA-256 of the prefix and the ledger CBOR of `[[effectId, topic, payload], …]` in kernel order, where `effectId = applicationEffectId(request, slot, 0)` and `request` is the fact's Chronolog `CommandRequestIdentity` `{logId, topic: 'application', partition, author, commandId}`; `formal/lean/ChronologLedger/Effects.lean` computes the same), `chronolog-ledger/step-input/v3` (it also commits to `effectRequestKey` = `commandRequestKey(request)`) and `chronolog-ledger/step-program/v2` (the interpreter; `ledgerStepBinding`, `packages/runtime/src/proof-backend.ts`). A witness is the CBOR record `chronolog-ledger-witness/v4` (`encodeLedgerWitness`): a tables root and the CAS nodes read under it; it has no digest of its own (Spec 05).
  * `chronolog-ledger/page-log-cut/v1` (`cutHash`, `packages/runtime/src/attest.ts`): a final cut as one hash, for the committee's `ExecutionSignable`.
* **Signed messages.** A required signer signs the 32 raw bytes of `sigPayload`, and each signer of a statement the 32 raw bytes of its digest (`LedgerSignatureVerifier`, `packages/ledger-program/src/kernel.ts`), under Chronolog's ML-DSA context. Until 2026-12-22 they signed the hex text of the digest; those signatures no longer verify. The Lean-parity fixtures sign the same bytes with a SHA-256 test double.
* **Chronolog-owned preimages the ledger reads** (§4): the anchor statement (`chronolog/anchor/v1`), the fact signature payload (`chronolog/fact/v1`), `computeFactId` = `SHA-256(payload ‖ signature)`, and the FIPS 204 ML-DSA context `chronolog/ML-DSA-65/v1`.
* A `CRL` program's ref (`programRef`, `packages/crl-ref/src/ast.ts`) is Chronolog's CAS node hash, framed like `hashDomain` under `chronolog/cas/v1` over the CBOR node `[encodeProgram(p), []]`, never raw content SHA-256.

### 2.3 Strict Ledger CBOR profile

Ledger canonical structures (`IntentBody`, `VersionedObject`, ledger table values, `ClaimBundle`, `CertifiedExport`, anchor policies, `CRL` ASTs) are encoded by `encodeLedgerCbor`, a closed profile on top of Chronolog's canonical CBOR encoder (`encodeCanonicalCbor`, `assertCanonicalCbor`):

* RFC 8949 deterministic CBOR: definite lengths, shortest integer heads, unique map keys in bytewise order of their encodings, and a re-encode equality check on decode. Maximum depth 32. Map keys are texts only, so their order is: shorter ones first, then by their bytes. A byte order mark in a text is a character like any other. One transition, statement, import or piece of evidence takes at most 1 MiB (1,048,576 bytes), and what holds many of them 16 MiB. Anything larger does not decode (`codec:invalid_cbor`). A genesis is one such value of at most 16 MiB, but it travels in the fact that binds the ledger, which Chronolog takes up to 2 MiB, and its rows are hex there: less than 1 MiB of rows gets through today. `LedgerSession.bind` refuses a larger one before it is signed (`LEDGER_GENESIS_TOO_LARGE`).
* No floats, simple values other than `false`, `true` and `null`, negative integers or tags.
* Every `U64` decodes to `bigint`. Every `U256` is `bstr(32)`, unsigned big-endian.
* `PrincipalId`, digests, `ObjectId` and `ResourceId` are `bstr(32)`. An ML-DSA-65 key is `bstr(1952)` and a signature is `bstr(3309)`. `CasRef` = `['cas', bstr(32)]`.

`encodeCanonicalCbor`, `assertCanonicalCbor`, SHA-256 and the byte helpers come from `@chronolog/peer-session/canonical`, in Node and inside the bundled reducer. Inside the reducer three of them are written for an engine without a JIT (`sandbox-canonical.ts`): hex goes four bytes at a time, and SHA-256 is `chronolog:crypto`'s, which is the same Chronolog function in Node, a page's Worker and workerd. The binding pins that builtin, as it does for signatures. A host without it cannot load the program and so has no outcome at all; there is no other hash to fall back to. An answer that is no digest is a host fault, never a refusal. A wrong digest gives that host another tables root than everyone else. The ledger keeps no copy of any Chronolog module.

---

## 3. Sovereign Domains

### 3.1 The domain record

The record is Chronolog's `DomainRecord` (`log-session-types.ts`), re-exported by `packages/core/src/domains.ts`: `domain`, `topics`, `isDefaultDomain`, `lane`, `finality` (a `VerifierBinding`), `privacy`, `factFuel` and `uses` (the registry names the domain may load). The genesis states one for every domain; the authority domain rotates its parts (`domain_lane`, `domain_finality`, `domain_privacy`, `domain_uses`), registers programs (`registry_entry`) and seals either. Chronolog refuses what it cannot run (`DOMAIN_LANE_INVALID`, `DOMAIN_LANE_FINALITY_MISMATCH`, `DOMAIN_RECORD_INVALID`, `FINALITY_*`). The ledger defines no record, carrier or validity rule of its own.

What the ledger adds is a **registration** (`ledgerRegistration(domain)`, `packages/runtime/src/ledger-session.ts`):

* a registry entry `{registry: 'interpreter', name: 'crl', ref: CRL_INTERPRETER_REF, profile: 'chronolog-ledger/crl/v1'}`, where the ref is the interpreter's Chronolog content address;
* `crl` among the ledger domain's `uses`;
* seals on both (default), so nobody can swap the interpreter under existing value.

`createLedgerLog` puts the registration in the genesis authority. `LedgerSession.register()` adds it to an existing log (needs `govern`), so a ledger can join a page log that was not made for it.

Rules:

* **Consensus is chosen per domain.** `createLedgerLog({finality, ledgerFinality})` gives the ledger domain its own signers. External engines only produce evidence; the pinned verifier the record names decides.
* **Fail closed.** A replica uses the ledger domain only while its registration is in force: `INTERPRETER_UNREGISTERED`, `INTERPRETER_UNLISTED` (not in the domain's `uses`), `INTERPRETER_UNSUPPORTED` (another ref or profile than this replica runs). Nor does it follow one whose `ledger` topic was ever bound to another program (`LEDGER_PROGRAM_UNSUPPORTED`), to a config for another log, domain or interpreter (`LEDGER_CONFIG_INVALID`), or from an initial state no genesis makes (`LEDGER_GENESIS_INVALID`); replacing such a binding does not mend it.
* **Proof verifiers.** None is registered by the ledger yet. Proof backends are checked through `LedgerProofBackendRegistry` ([Spec 06 §2.4](06-COMPOSITION-AND-MINIMAL-CORE.md)).

### 3.2 What runs on 0.3.3

Chronolog runs two lanes: `authored-order` with the `anchor-quorum` verifier (§3.3), and `settled-sequence` with the `sequencer`, `crash-quorum` and `bft-qc` verifiers (§3.4). Whoever makes the log chooses one for the ledger domain. The log's authority domain is always on `authored-order`.

* **Chronolog orders and folds.** `createLedgerLog` builds a page log whose ledger domain (default `escrow`) holds the `ledger` and `effects` topics, plus any other domains. `LedgerSession` is a replica over a hostless `LogSession`; replicas sync peer to peer (`reconcilePeerSessions`).
* **The economic reducer is a pinned page-log program.** `bundleLedgerReducer` bundles the transition kernel (`kernel.ts` and what it imports, `reducer.ts`, `state.ts`, `crl-call.ts`) into one deterministic ES module; `LedgerSession.bind` binds it to the `ledger` topic with a signed `LedgerProgramConfig` (`chronolog-ledger-program/v2`: `crl`, `predicates`, `logId`, `domainId`, `authorityCutMs`, `maxFuel`, `revokedPrincipals`, `caps`, `programs`). The topic state is small JSON, `{format: 'chronolog-ledger-state/v3', tables: 'cas:sha256-<hex>'}`: the tables root (§2.2). `chronolog/effects` reads an effect intention through the ledger's query, from the tree. The reducer reads and writes the tables through `chronolog:prolly`; Node code uses `@chronolog/peer-session` prolly over a CAS (`node-tables.ts`), and both give byte-identical roots. A binding's genesis entries sit in the state's `pending` map until the first accepted transition writes them into the tree (§5.1, ask 6). One commitment chain runs from the checkpoint `stateRoot` through the topic state and the tables root to each entry. The ledger has no fold engine, fact log or checkpoint format of its own.
* **Predicates run in the pinned interpreter.** `LedgerSession.config()` binds `predicates: 'wasm'`: `crl-interpreter.wasm` through `chronolog:wasm` `invokeJson` (`eval_crl_json`). `'reference'` (`crl-ref` inside the reducer) stays as the second engine; both agree with the Lean model on outcome and statement fuel (`conformance/transition-parity.test.ts`). Chronolog charges one fuel per 10,000 wasm instructions; `conformance/transition-parity.test.ts` pins what the escrow predicates cost.
* **Fact fuel.** The ledger domain's `factFuel` is `LEDGER_FACT_FUEL` = 5,000,000, set in its record. The prolly calls of a fact cost 50 fuel for the escrow fund and 44 for the release (`conformance/prolly-parity.test.ts`).
* **Payouts in the same fact.** A transition that pays out writes an effect intention under `ctx.effectId` in the ledger state. `LedgerSession.submit` adds one `effects` `release` part per new intention to the same fact. To know them it simulates the transition first, and that is all the simulation is for: every replica judges the fact when it folds it. Only the predicate of a consumed object writes an effect, so a transition that consumes none, such as a payment between accounts, is written without one, also when it grants, revokes, withdraws in a contract's name or makes a supply (`conformance/transition-parity.test.ts` compares both ways on every scenario). The closed `chronolog/effects` program refuses a release whose intention or payload digest does not match, which refuses the whole fact. `finalRelease(effectId)` reads the release at the final cut.
* **Results are authoritative through `queryFinal` and `factStatus`.** `submit` returns the provisional outcome (`accepted` or the reducer's refusal code). `status(factId)` is `factStatus`; `readFinal()` is `queryFinal(domain, 'ledger', null)`, `{kind: 'final', value, binding, cut}` or `{kind: 'pending', reason}`. A provisional result may later be refused: the fact is `late`, or something settled before it (§3.4). Final reads also need the registration in force at the final cut: before it, `readFinal` is `pending` with `unregistered-at-cut`, `finalRelease` and `exportCheckpoint` are null and `status` stays `provisional`.
* **Checkpoints** are Chronolog's `chronolog-checkpoint/v4`. `installLedgerCheckpoint` has an owner or admin sign the claim (`signCheckpointClaim`), hands the target the authority domain's facts and anchors, and installs the bundle on a hostless replica (`installCheckpoints`). A public checkpoint names the content its state references by root (`externalPublicRoots`) and leaves a reader to fetch it; ledger replicas have no host to fetch from, so the closure is copied once the claim is accepted, each node checked against its hash, and an incomplete closure is refused (`CHECKPOINT_CONTENT_INCOMPLETE`). Installing a checkpoint records no `checkpoint-trusted` evidence yet.
* **A `SettlementQC` is evidence for others.** It says which state a weighted committee folded and is checked offline (`verifySettlementQC`; `examples/committee-demo`, [Spec 06 §2–§3](06-COMPOSITION-AND-MINIMAL-CORE.md)). It never feeds the finality of its own domain, on either lane; another ledger may act on a state it certifies (imports, Spec 06 §1.4). The batch certificates that make a `settled-sequence` domain final are Chronolog's and something else (§3.4).

### 3.3 Anchor finality

The `anchor-quorum` verifier is Chronolog's anchor finality, used directly. It makes the authority domain final on every log, and a ledger domain on the `authored-order` lane:

* **Statements.** Each signer publishes hash-chained `AnchorStatement`s per domain. `AnchorBook` holds them and detects equivocation.
* **Decision.** `decideDomain` accepts a fact once signers of weight `q` list it, and refuses it once the weight that failed to list it (by a first statement dated at or after `authorTime + slackMs`) passes the refusal quorum. The policy's `equivocators` weight `e` raises that refusal quorum, so signers of weight up to `e` that show replicas different chains cannot make them decide differently (Chronolog `docs/FINALITY.md`). The final cut stops before the first undecided fact and never moves back, and a refused fact stays refused. `refusalOf(factId)` reports `{code: 'late'}`. `formal/tla/AnchorConsumption.tla` keeps the two counterexamples (`-mutant`, `-rawcut`) that led to the last two rules.
* **Policy.** `SettlementPolicy = 'none' | {signers: {roles?, keys?}, quorum?, slackMs?, intervalMs?, maxFutureSkewMs?, equivocators?}`, built with `notaryPolicy(key)` or `committeePolicy(signers, quorum)`, a signer being a key or `{key, weight}`. `committeePolicy` tolerates equivocating weight `floor((W - 1) / 3)`; the committee demo needs weight `floor(2W / 3) + 1`.
* **Offline use.** A ledger verifier that has no authority state needs signers given by key. `AnchorPolicy` is a `SettlementPolicy` with `signers.keys` and no roles (`anchorPolicyProblem`). `decideAnchorFinality({logId, domain, policy, statements, facts})` feeds the statements to `AnchorBook` and calls `decideDomain` with that fixed roster; it returns the decisions, `finalThroughMs`, the accepted `finalFacts` in authored order and each signer's tip. It fails with `anchor:policy_invalid`, `anchor:unknown_signer` (a statement from a non-signer) or `anchor:invalid` (a statement the book rejects). `anchorPolicyHash` digests the policy. No ledger code builds an `anchor-quorum` `FinalityFaultModel`.
* **Finality certificates.** A `FinalCutInput` carries Chronolog's `chronolog-finality-certificate/v2` for the domain's cut, imported from `@chronolog/peer-session`. `finalCutOf` derives the cut, statement hash, predecessor, accepted-set root, count and authority certificate ref from it; `verifyFinalCuts` runs Chronolog's `verifyFinalityCertificate` over the CAS holding the certificate's genesis, facts and evidence and returns each verified cut with its log id and authority cut (`packages/core/src/final-cut.ts`). On the `settled-sequence` lane the certificate's cut is a height, and the input adds that batch's time ([Spec 02 §2.2](02-TEMPORAL-SEMANTICS.md)).
* **Effective time.** A transaction's effective time is its fact's signed `authorTime`. Anchor finality bounds it: a fact authored more than `slackMs` before the signers list it is refused as `late`, and one dated more than `maxFutureSkewMs` ahead is held. A time-bound predicate such as an escrow deadline is exact on the authored clock, and the author's clock is trusted only to within `slackMs`. Contracts choose their deadlines with that margin.
* **Authority.** Chronolog reads its own authority state (roles, bindings) at the fact's authored time from the authority domain, and the authority domain's final cut caps every other domain's cut. The ledger's own authority is the signed binding config: the `authorityCutMs` intents must name (the authority domain's final cut, in author-time ms; a mismatch is `auth:authority_cut_mismatch`), revoked principals, and the names of the roles predicates may ask about (`roles`). Who has those roles comes from Chronolog's authority state at each fact. Changing the config is a rebind. Signer keys travel with each transition and prove themselves (a principal id is the hash of its key).

### 3.4 Ledgers whose members agree on an order

On the `settled-sequence` lane the ledger's members put its facts into batches, one after another, and sign each batch. What is in a batch is final and stays where it is: nothing that comes later goes before it. Writes still show at once, as on the other lane. The lane is chosen when the log is made, with a preset of `packages/runtime/src/profiles.ts` spread into `createLedgerLog`:

| Preset | Who orders | It stops when | A member that lies can |
| :--- | :--- | :--- | :--- |
| `ordered(key)` | one service or device | that one is away | do anything the order allows: leave facts out, put one spend before another, tell two replicas different things |
| `replicated(keys)`, 3 or more | most of the members (Raft) | half of them are away | the same |
| `consensus(members)`, 4 or more, with weights | members with more than two thirds of the weight (Malachite) | a third of the weight is away | nothing, while liars weigh less than a third in all |

`personal`, `team` and `market` are the presets of the `authored-order` lane. No member can write a payment for someone else on either lane: a transition carries its signers' keys, and every replica runs every fact itself.

**Running a member.** `takeSeat(ledger, {store})` joins the committee and `runMember(ledger)` does what is due. The store keeps what the member voted for. It must outlast the process: a member that forgets could vote twice at one height, and then counts as a liar. A member that lost its replica but kept its votes starts again from a checkpoint. A single orderer has no seat and no votes; `runMember` settles for it.

**How long it takes.** A batch settles only facts dated before the authority domain's final cut, because a role taken away a moment ago must count. So `slackMs` of the authority domain (1 s in the presets, 0.4 s for one orderer) is a floor under every payment's time to final. It is also how late a change of roles may reach the members. **On Chronolog up to 0.3.3 nothing turns final while writes come closer together than `slackMs`**, only once there is a pause that long (§5.1, ask 1); wait for 0.4.0 before a busy ledger uses this lane. The presets hold a member that dates its batch ahead to 2 s; Chronolog's own limit is a minute, and such a batch holds up the ones after it.

**What is guaranteed, and what is not.** With liars below a third of the weight, two replicas never settle different things. With a third or more there can be two histories, each with a valid certificate, and an honest replica believes the one it saw first. No protocol of this kind can do better. What honest replicas get is evidence: as soon as they meet, each holds two certificates for one height, and whoever signed both is named. Then nothing more turns final for them until the log's governance says which history goes on (`start: {height, head}` in a new `domain_finality`). A replica that had settled the other one must start again with an empty store.

**`LedgerSession.dispute()`** tells an app of this: which batch the histories part at, who signed both, and which facts this replica had shown as final and takes back, with their outcomes. Those are `provisional` again, `readFinal` is `pending` with reason `disputed`, and there is no release and no checkpoint. It can only happen when a third or more of the weight lies; under `ordered` and `replicated`, one member is enough.

**Who makes the authority domain final is a choice of its own** (`authorityFinality`), and each answer has its price:

* **The members** (what the presets do). No one but the committee can stop the ledger, the owner included. But a committee that lost too many members for good cannot be replaced: naming another one is an act on the authority domain, which the same members would have to make final.
* **The owner**, or another key or group: `{...consensus(members), authorityFinality: notaryPolicy(owner), voters: []}`. A committee that is gone or in dispute can be replaced. But the ledger settles nothing while that key is away, since batches wait for the authority domain's final cut: whoever holds it can stop the ledger, though not change what is final.

**Who may name another committee** is `voters` (Spec 10 §2). Under `consensus` and `market` the members themselves, by more than two thirds, and no owner alone. With `voters: []` the owner alone: then the members order the ledger, but whoever holds the owner's key can replace them.

**Changing the committee.** `domain_finality` for the ledger domain names the next one; where the voters govern, `LedgerSession.propose` it with `changeVoters`. The old members run on until a batch has settled under an authority cut past that act; from then on the new ones order. With vaults on other ledgers the order of the steps matters, and Spec 06 §1.4 gives it. Until Chronolog 0.4.0 only the ordering may move, never who makes the authority domain final (§5.1, ask 2): with the presets, the old members have to go on signing the authority domain.

---

## 4. Chronolog Primitives the Ledger Consumes

| Primitive | Chronolog 0.3.3 | Ledger use | Parity check |
| :--- | :--- | :--- | :--- |
| **Page fact** | `UnsignedFact` (`kernel/src/codec.ts`): record version `v: 1`, an ML-DSA-65 `author` key, a signed `authorTime`, `target` and `label`. Signed over `chronolog/fact/v1 ‖ payload`; `factId` = `SHA-256(payload ‖ signature)`. | A ledger fact carries one `TransitionIntent` as a command part. Its `factId` and `authorTime` are Chronolog's. | — |
| **Authored order** | `compareAuthored`: `authorTime`, then `factId` (`peer-session/src/log-entries.ts`). Every domain uses it, the authority domain included. | The reducer sees facts in Chronolog's order; the ledger has no TS ordering code. Lean models the key (`authoredOrder`, `Frontiers.lean`). | — |
| **Anchor finality** | `AnchorStatement`, `AnchorBook`, `decideDomain`, `quorumOf`, `notaryPolicy`, `committeePolicy`, `resolveSettlement`, `settlementPolicyProblem`, `signAnchorStatement`, `verifyAnchorStatement` (`peer-session/src/log-anchors.ts`). | Imported, partly re-exported, and called directly by `packages/core/src/domains.ts` (§3.3). | — |
| **Finality certificate** | `chronolog-finality-certificate/v2`: codec, decided and held sets, `verifyFinalityCertificate`, `createFinalityCertificate`, `certifyDomain`. | The certificate of a `FinalCutInput`, checked by `verifyFinalCuts` (§3.3). | `conformance/finality-certificate.test.ts` |
| **Agreed order** | The `settled-sequence` lane: `sequencerPolicy`, `crashQuorumPolicy`, `bftPolicy`, `publishBatches`, `joinCommittee`, `SequenceCertificate`; the consensus engine in `@chronolog/materializer` (`engine.wasm`: Malachite and Raft). | `ordered`, `replicated`, `consensus`, `runMember`, `takeSeat`, `dispute` (§3.4). | `packages/runtime/src/ordered-*.test.ts`, `conformance/ordered-export.test.ts` |
| **Late refusal** | `refusalOf(factId)` → `{domain, code: 'late', reason: 'authored before a closed window'}`. | `LedgerSession.refusal(factId)`. A refused ledger fact is an ordinary rejection of the provisional transaction. | — |
| **Opt-in finality** | `LogOperation.finalized()`, `LogApplicationSession.whenFinal(domain)` and `.finality(domain)`, `LogSession.queryFinal(domain, topic, input)`, `factStatus`. | `LedgerSession.status`, `readFinal`, `finalRelease`; called only where a reader opts in (§1 invariant 1). | — |
| **Canonical CBOR** | `@chronolog/peer-session/canonical`: `encodeCanonicalCbor`, `assertCanonicalCbor`, `DEFAULT_DECODE_LIMITS`, `sha256`, byte helpers. | Under `encodeLedgerCbor` (§2.3). | — |
| **Prolly** | `@chronolog/prolly` through `@chronolog/peer-session` (`createEmptyProllyTreeSync`, `mutateProllyTreeSync`, `getProllyEntrySync`, `rangeProllyEntriesSync`, `proveProllyLookup`, `verifyProllyProof`, `ProllyProof`); the `chronolog:prolly` reducer builtin. | The ledger tables tree (§2.2) and export openings (Spec 06 §1). | `conformance/prolly-parity.test.ts`: Node and builtin roots equal; empty root pinned |
| **ML-DSA-65** | `signMLDSA65Sync`, `verifyMLDSA65Sync`, `mldsa65PublicKeyFromSeedSync`; `chronolog:crypto` `verifyMLDSA65` in a reducer. | Ledger tests sign with real ML-DSA-65 keys; only the Lean-parity fixtures use a labelled SHA-256 double, because the Lean oracle has no ML-DSA. | raw 32-byte digests verify, and altered ones do not |
| **WASM instrumentation** | `instrumentWasmModule(bytes, {memoryMaxBytes, forbidFloats, …})` adds fuel and depth globals; `forbidFloats` refuses float types and instructions. | The interpreter passes `forbidFloats`; `assertFloatFreeWasm` keeps the same gate for a verifier that loads the interpreter without Chronolog. | results byte for byte, fuel trap, the float gate |
| **zk** | One sequence verifier (`chronolog_zk_verify(receipt, journal)`), journal formats `chronolog-sequence-*/v1`, `chronolog-page-*/v1`, `chronolog-wasi-process-run/v2`. | To be the first entry of the proof-verifier registry (§3.1); not yet registered. | — |
| **Checkpoint** | `chronolog-checkpoint/v4`: a final fold through `throughMs`; `signCheckpointClaim`, `installCheckpoints`. | `exportCheckpoint`, `installLedgerCheckpoint` (§3.2); the committee demo's execution QC signs its state root. | — |
| **Effects** | The closed `chronolog/effects` program (`EFFECTS_PROGRAM_REF`, `effectPayloadDigest`); `createSessionEffects` releases effects at finality. | What a guarded consumption did, released in the same fact (§3.2). | `conformance/effect-ids.test.ts` |

Not in Chronolog and not to be reintroduced: `ApplicationSpace`, `LogApplicationSpace`, `NotaryCut` / `VerifiedNotaryCut`, settlement RPCs, receipt-time order.

---

## 5. Upstream Asks

### 5.1 Open asks

1. **Closing the authority domain under steady writes.** `publishAnchors` closes it past the newest fact of a `settled-sequence` domain only, and that one's slack has never passed while others follow it, so batches wait for a pause in the traffic. Fixed in 0.4.0.
2. **Rotating who makes the authority final.** A new `domain_finality` for the `authority` domain moves the lane's checks to the new signers but not the rule that decides the authority itself, so after one the log is never final again. Until this is fixed (0.4.0) nobody may do it on a log that holds value (§3.4, "Changing the committee"). `packages/runtime/src/ordered-committee.test.ts` has the whole handover marked as failing.
3. **The batch's time in the finality certificate, and no two batches of one time.** A `settled-sequence` certificate names a height and a head; the time stands only in its evidence, so `FinalCutInput` repeats it. Two batches may carry one time, and then a vault cannot tell which of two states is later (Spec 06 §1.4).
4. **The `optimistic` and `zk-validity` verifiers** (SOVEREIGN_DOMAINS §3).
5. **A nested `ctx.query` stack that admits any module the outer budget admits.** Chronolog gives a nested runtime an eighth of its module's source length, 8 to 32 KiB. The ledger's 160 KB module gets 20 KiB, and evaluating the kernel's initialisers overflows it, so `bundle.ts` wraps the kernel in a function run on first use.
6. **Peer CAS fetch.** Program bytes and state nodes a replica lacks should come from peers over the fact link, not only from a host. Today `openLedger` and `putModule` seed every replica's CAS, `installLedgerCheckpoint` copies the state's content (§3.2), and a binding carries its genesis entries in the state's `pending` map instead of as a tables root (`state.ts`).
7. **A byte-ABI wasm invoke that reports traps by kind.** `chronolog:wasm` should call an exported function with input bytes and return output bytes, metered, and say whether a trap was the module's own (arena exhaustion) or Chronolog's fuel or stack limit. The reducer could then call `eval_crl` and read `arena_status` instead of `eval_crl_json` over hex (`crl-call.ts`).
8. **Declared capabilities in `ctx.can`.** A log can declare a capability such as `escrow.arbiter` and put it in a role, but a program may only ask for Chronolog's own six names, and any other is `capability:unknown`. The ledger already takes roles from `ctx.can` (`rolesOf` in `reducer.ts`), so it needs no change once declared names are answered. Chronolog `docs/AUTHORITY_MODEL.md` §2.3 and §8 describe them.
9. **A small entry for reading authority.** A page's Worker file needs `registryAt`, `domainUsesAt`, `domainPrivacyAt`, `domainLabel`, `STANDARD_USES`, the runtime manifest and the effect readers. They come from the package's main entry, which brings its engine along: about 600 KB of the ledger's 1.2 MB Worker file (`packages/page`). These functions in an entry of their own would leave under 100 KB of code beside the reducer and the interpreter.
10. **Seats: a committee named by account** (Spec 10 §2). Today a committee is a list of keys and weights, and no rule ties a key to a person. What the ledger needs:
    * *A seat per account*, with three keys: one that signs votes, one for recovery, and an ML-KEM key that opens shares of sealed entries. A seat key holds no other right and is no device of the account.
    * *A committee policy that names the accounts*, whose keys are read from their seats. One account has one seat.
    * *Replacing a key.* The account's own present key, or a device the account had before, asks for it. It counts after a wait, and any other device of the account can cancel it meanwhile. The guardians' `recovery_request`, `cancel_recovery` and `recover` have this shape, but there a host's attestation of the account is enough to ask. Here it must not be.
    * *A change of the committee* counts only with a quorum of the present one, a quorum of the next one and every new seat (Spec 09, `SeatChange.tla`). `quorum` proposals give the first of the three.
11. **What the next batch must contain** (Spec 10 §3): a member's list beside its precommit, the certificate's hash in the header, and the rule in `SequenceCommittee`. With Spec 09's header, so that the format changes once.
12. **Where a quorum's gate leaks, and withdrawals.**
    * *Approvers leave only through the quorum.* Adding one needs a proposal, but whoever holds `admit` can take one out alone, down to the threshold, and then every one left has a veto.
    * *A gated `admit` should gate grants and invitations.* `checkGrant` asks for `admit` without the gate, so `grant`, `revoke_grant`, `invite` and `revoke_invite` pass for any role that holds nothing gated, and the last for every role. The ledger therefore gates `write` too (`GATED` in `voters.ts`), which leaves roles that only read and the withdrawal of an invitation.
    * *`withdraw` should be refused where a domain is ordered.* 0.4.0 refuses it only on logs with a domain whose batches name its state (`stateBefore`, `AUTHORITY_WITHDRAW_STATE_SIGNED`). The ledger's `consensus` does not set that yet, so it is not covered. A withdrawal can stop a payment that is not final under every ordering policy.

### 5.2 On Chronolog `main`, after 0.3.3

Nothing the ledger waits for.

### 5.3 Closed

By 0.3.3: the `settled-sequence` lane with the `sequencer`, `crash-quorum` and `bft-qc` verifiers (§3.4). By 0.3.2: `applicationEffectId` and `commandRequestKey` in `@chronolog/peer-session/effects`; `readSessionEffects`, from which `LedgerSession.finalRelease` returns a `VerifiedEffectRelease`. By 0.3.0:

Canonical exports; hostless `installCheckpoints` and `bindTopic`; per-domain `factFuel` and 10,000 wasm instructions per fuel; `verifyMLDSA65` over raw bytes; genesis domain records with the `domain_*` and `registry_entry` relations; the finality certificate; weighted anchors (`CR-7`); `forbidFloats` (the first part of `CR-6`). Still open from the older `CR` list: the extended `nanoda` checker (`CR-6`), which Phase 3 needs, and the proof-verifier registry in `@chronolog/verify` (`CR-8`), which Phase 5 needs.

---

## 6. Owner Decisions and Open Questions

Decided (2026-12-14):

1. Consensus, privacy and registries are chosen per domain and declared in the authority domain (§3.1).
2. The ledger uses Chronolog's anchor finality, CBOR, checkpoints and effects directly. It keeps no fact log, fold engine, checkpoint format, settlement batch, settlement tracker, epoch rollover, consensus engine, settlement RPC, or hand-written signature, hash or CBOR code.
3. The proof-verifier registry, the interpreter registry, validity proofs and witnesses are kept.
4. A ledger is on the `authored-order` or the `settled-sequence` lane, as whoever makes its log chooses (§3.4). Replaces: authored order only, until upstream has the other lane.
5. **One state commitment (O1, landed in `e904b01`; Lean `f8f81ef`).** The ledger tables live on one Chronolog prolly tree and the tables root is the ledger state commitment (§2.2). The topic state is `{format: 'chronolog-ledger-state/v3', tables, pending?}`. An export opening is a Chronolog `ProllyProof` of `objects/<hex stateKey>` under `domainStateRoot`; a witness (`chronolog-ledger-witness/v4`) is the CAS nodes the kernel read. The ledger keeps no table commitment, topic-state digest or domain header of its own.
6. **Cuts and times, not heights (O2, landed in `78f8485`; Lean `8cfa5d5`).** Page logs have cuts and times. Every ledger field that counted heights is a cut or a time in author-time ms: `authorityCutMs` (intents, agreements, binding config, `FinalCutAuthorityLink`, `CommittedAuthorityLink`, `ClaimSubject`), `validFromMs` / `validUntilMs` and `TemporalBound {validFromMs, expiresAtMs, expiresAtAuthorityCutMs}` (inclusive, against the fact's `effectiveTimeMs`; the authority-cut bound against the intent's `authorityCutMs`), `RevocationAnchor.minAuthorityCutMs`, `ConsumedMarker {txId, factId, authorTimeMs, object}`, `ExportMarker.consumedAtMs`. One `FinalCutInput {kind: 'final-cut', logId, domainId, orderingMode, contractHash, certificate, authorityLink: {authorityCutMs, authorityRoot}, dependencies, closedEnvironment}` is the one final input; its cut (`finalThroughMs`), statement hash, predecessor, input commitment and fact count are derived from the Chronolog finality certificate (`finalCutOf`), never stored. Heights, epochs and batch indices are gone from ledger types.

Open:

1. CRL AST quotation in the Lean checker: now, or after the interpreter? Recommended: later.
2. Which parts of the ledger domain's record may rotate once it holds value. The registration is sealed by default (§3.1); `finality` is not.
