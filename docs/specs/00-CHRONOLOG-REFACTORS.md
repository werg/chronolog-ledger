# 00 — Chronolog Integration: Sovereign Domains and Upstream Asks

**Status:** Active foundational specification (2026-12-23). It states what the ledger takes from Chronolog and what it still asks upstream.
**Target upstream:** `@chronolog/peer-session` and `@chronolog/state-tree` **0.4.0**. The ledger vendors nothing.
**Design:** Chronolog's `docs/BATCH_PROGRAMS.md`, `docs/STATE_TREE.md`, `docs/SOVEREIGN_DOMAINS.md` and `docs/FINALITY.md`. Steps of that design that Chronolog does not run yet are upstream asks in §5.

---

## 1. Purpose and Firm Invariants

`chronolog-ledger` is a downstream repository on top of Chronolog:

* **Path A (architecture):** Chronolog is the distributed computing runtime. Each computation declares and verifies the agreement, availability, disclosure and computational evidence it needs.
* **Path B (economic core):** a versioned capability-object / extended-UTXO resource model with transaction-level composition and a predicate-independent Universal Conservation Checker. A ledger is a domain of a log whose topics are bound to one WebAssembly module, the kernel in Rust (`crates/ledger`, §3.2).
* **Path C (deployment):** a public settlement hub, built from the same imports and anchor finality as everything else.

Nothing is publicly launched. Breaking changes are preferred to compatibility shims, and there is one way of doing each thing. Keeping a function does not justify keeping the infrastructure it used to run on.

### Firm invariants

1. **Apps never wait for finality in normal paths.** A write is folded locally and shown at once; peers see it when it arrives. Finality is opt-in: `op.finalized()`, `app.whenFinal(domain)`, `session.queryFinal(domain, topic, input)` and `factStatus`. A ledger settlement, such as an escrow payout exported to an outsider or an offline verifier's check, is one such opt-in. Ordinary ledger flows, examples and templates do not wait. A later `late` refusal is handled as an ordinary rejection.
2. **No dependency on a trusted notary.** Finality comes from the verifier each domain declares (§3). A Tendriller page uses the host's debounced notary by default (`notaryPolicy(hostKey)`), but neither Chronolog nor the ledger depends on it.
3. **Pages are peer-to-peer on Chronolog primitives.** Facts and anchors travel over the existing peer and fact paths. The ledger adds no host-relayed data path and no settlement RPC.
4. **Chronolog code is used, not re-implemented.** Anchor finality (`AnchorBook`, `decideDomain`, `notaryPolicy`, `committeePolicy`, `SettlementPolicy`), the finality certificate, prolly trees and proofs, canonical CBOR, checkpoints and effects come from Chronolog (§3–§4). The ledger keeps its own code only for what Chronolog does not have: the resource model, CRL, imports between ledgers and what a committee signs.
5. **Pure post-quantum baseline:** ML-DSA-65 (FIPS 204), ML-KEM-768 (FIPS 203) and SHA-256. ML-DSA-65 is Chronolog's zero-import wasm module (`mldsa65.wasm`), loaded from Chronolog's package. SHA-256 is the one that package exports. The ledger has no hand-written signature, hash or CBOR code.
6. **Tier-1 determinism:** verification, folding and proof verification give bit-identical results across Node.js, browsers and `workerd`, with no host-native addons on the verification path.
7. **Device faults never decide facts:** an unexpected interpreter response or a failed host call raises `HostFaultError` (`packages/core/src/types.ts`). It is thrown, never turned into a deterministic rejection code. Missing content during a fold is Chronolog's to handle.
8. **Proofs are Chronolog's, and are developed there.** A proof system is a verifier in the log's registry (an entry of the kind `proof`), never a second path of the ledger's own. What is laid out so that a proof stays small and cheap is Chronolog's `docs/PROOFS_BY_DESIGN.md`.

---

## 2. Schema Ownership, Hashing and Ledger CBOR

Every canonical type has exactly one owning specification; the others import it. Wire tags freeze only after the independent Lean 4 and TypeScript evaluators pass the golden conformance vectors ([Spec 06 §5](06-COMPOSITION-AND-MINIMAL-CORE.md)).

### 2.1 Single-owner schema registry

| Owning spec | Types and schemas owned |
| :--- | :--- |
| **Spec 00** | `principalId`, the hash preimage registry (§2.2), the Strict Ledger CBOR profile (§2.3), the ledger's registration and `AnchorPolicy` (§3; the domain record is Chronolog's), the Chronolog primitives the ledger consumes (§4) and the upstream asks (§5). |
| **Spec 01** | No format. The questions a reader keeps apart, and the ways to believe a state. |
| **Spec 02** | The shared types of its §2, and the ordering lanes as the ledger uses them. |
| **Spec 03** | `ResourceId`, `ResourceDescriptor`, `ResourceEntry`, `ObjectRef`, `OwnershipGuard`, `VersionedObject`, `Capability`, `GrantRecord`, `StatementCore`, `SignedStatement`, the contents of the twelve ledger tables, `ProposedObject`, `IntentBody`, `TransitionIntent`, the consumption effect, the conservation checker and the six-stage kernel (`executeTransition`). |
| **Spec 04** | `CRL` AST and types, the context predicates see, the Lean evaluator, cost semantics, the `crl-interpreter.wasm` ABI, the extended `nanoda-lean4.wasm` checker, `chronolog-proof-cert/v2`. |
| **Spec 05** | The ledger topic's storage (`LedgerStateJson`), the layout of the twelve ledger tables on one Chronolog prolly tree (keys, values, domain `chronolog-ledger/tables/v1`), the tables root as the ledger state commitment, what a witness holds, scaling targets. |
| **Spec 06** | `LedgerImport` and `ImportSource`, what a committee signs (`CommitteeConfig`, `ExecutionSignable`, `SettlementQC`), the Minimal Core demo, the Phase 0–7 roadmap, the 11 golden conformance vectors. |

### 2.2 Hash preimage registry

Every ledger digest is a `prefixedHash` (`packages/core/src/ids.ts`, over Chronolog's SHA-256), but for those that name another form here.

* **The ledger tables tree.** The twelve ledger tables (Spec 03 §1.3) live in one order-keyed Chronolog prolly tree with domain string `chronolog-ledger/tables/v1` and Chronolog's default chunker (target 32, min 4, max 256). An entry's key is the UTF-8 string `<table>/<lowercase hex of the table key>`; its value is the UTF-8 string of the lowercase hex of the canonical CBOR value. Chronolog's prolly hashes (`chronolog-prolly-{entry,inner,node,boundary,empty}/v1`) and CAS hash (`computeCasHash`, framed under `chronolog/cas/v1`) apply unchanged; the ledger adds no tree hash of its own. The **tables root** is the 32-byte CAS hash of the tree's root header (`cas:sha256-<hex>`); the empty tree's is `c8d2a2faffac41f71f26c294b42fd997ce116a1c15dc9bcbf768baf30e05b840` (`EMPTY_TABLES_ROOT`, `packages/ledger-program/src/state.ts`). It is the ledger state commitment and the `domainStateRoot` of every `ExecutionSignable` (Spec 05, Spec 06). `formal/lean/ChronologLedger/Prolly.lean` computes the same root, and `conformance/prolly-parity.test.ts` checks Node against the `chronolog:prolly` builtin.
* **ASCII-prefixed `prefixedHash(tag, ...parts)`** = `SHA-256(asciiTag ‖ parts)`. It is identical in Lean 4, Rust `no_std` and TypeScript. Every variable-length field is length-framed or self-delimiting CBOR, and the tags are prefix-free.
  * `principalId` = `SHA-256("chronolog/principal/v1" ‖ mldsa65PublicKey[1952])`. Chronolog main identifies principals by public-key hex; the port branch adds `principalIdSync` with this formula (§5.2).
  * `objectPrincipal`, the owner of an object's accounts (Spec 03 §1.3), = `SHA-256` of the Strict Ledger CBOR map `{ "chronolog-ledger/object-principal/v1": objectId }`. It is a map, so that a predicate can compute it. Its first byte is none a tag starts with, so no key has this id.
  * `txId` uses `chronolog-ledger/tx/v2`. `ResourceId`, fresh `ObjectId`, `sigPayload`, `requestKey`, a statement's `typeId` and digest use `chronolog-ledger/{resource,obj,tx-sig,request,statement-type,statement}/v1` (`ids.ts`, `transition.ts`, `types.ts`). `importId` and `objectPrincipal` are the SHA-256 of a one-entry map whose key is the tag (`chronolog-ledger/import/v2` for the first), so that a predicate can compute them (Spec 06 §1.4).
  * Domain records, registry entries and anchor policies are Chronolog's (§3); the ledger has no format for any of them.
  * What a committee signs uses `chronolog-ledger/committee/v2` (`committeeConfigHash`) and `chronolog-ledger/qc-exec/v2` (`executionAttestationPreimage`) ([Spec 06 §2](06-COMPOSITION-AND-MINIMAL-CORE.md)).
  * Steps and claims use `chronolog-ledger/step-input/v1` and the other tags of `packages/core/src/findings.ts` ([Spec 07 §3.1](07-DISPUTES.md)). An effect's id is Chronolog's `applicationEffectId(request, slot, 0)`, where `request` is the fact's `CommandRequestIdentity`; `formal/lean/ChronologLedger/Effects.lean` computes the same.
  * `chronolog-ledger/page-log-cut/v1` (`cutHash`, `packages/runtime/src/attest.ts`): a final cut as one hash, for the committee's `ExecutionSignable`.
* **Signed messages.** Whoever signs the entry in the log has signed the transaction in it (Spec 03 §2.1). Every other required signer signs the 32 raw bytes of `sigPayload`, and each signer of a statement the 32 raw bytes of its digest (`LedgerSignatureVerifier`, `packages/ledger-program/src/kernel.ts`), under Chronolog's ML-DSA context. Until 2026-12-22 they signed the hex text of the digest; those signatures no longer verify. The Lean-parity fixtures sign the same bytes with a SHA-256 test double.
* **Chronolog-owned preimages the ledger reads** (§4): the anchor statement (`chronolog/anchor/v1`), the fact signature payload (`chronolog/fact/v1`), `computeFactId` = `SHA-256(payload ‖ signature)`, and the FIPS 204 ML-DSA context `chronolog/ML-DSA-65/v1`.
* A `CRL` program's ref (`programRef`, `packages/crl-ref/src/ast.ts`) is Chronolog's CAS node hash: SHA-256 under the tag `chronolog/cas/v1` with its length in front, over the CBOR node `[encodeProgram(p), []]`, never raw content SHA-256.

### 2.3 Strict Ledger CBOR profile

Ledger canonical structures (`IntentBody`, `VersionedObject`, ledger table values, imports, certificates, `CRL` ASTs) are encoded by `encodeLedgerCbor`, a closed profile on top of Chronolog's canonical CBOR encoder (`encodeCanonicalCbor`, `assertCanonicalCbor`):

* RFC 8949 deterministic CBOR: definite lengths, shortest integer heads, unique map keys in bytewise order of their encodings, and a re-encode equality check on decode. Maximum depth 32. Map keys are texts only, so their order is: shorter ones first, then by their bytes. A byte order mark in a text is a character like any other. One transition, statement, import or piece of evidence takes at most 1 MiB (1,048,576 bytes), and what holds many of them 16 MiB. Anything larger does not decode (`codec:invalid_cbor`). A genesis is one such value of at most 16 MiB, but it travels in the fact that binds the ledger, which Chronolog takes up to 2 MiB, and its rows are hex there: less than 1 MiB of rows gets through today. `LedgerSession.bind` refuses a larger one before it is signed (`LEDGER_GENESIS_TOO_LARGE`).
* No floats, simple values other than `false`, `true` and `null`, negative integers or tags.
* Every `U64` decodes to `bigint`. Every `U256` is `bstr(32)`, unsigned big-endian.
* `PrincipalId`, digests, `ObjectId` and `ResourceId` are `bstr(32)`. An ML-DSA-65 key is `bstr(1952)` and a signature is `bstr(3309)`. `CasRef` = `['cas', bstr(32)]`.

`encodeCanonicalCbor`, `assertCanonicalCbor`, SHA-256 and the byte helpers come from `@chronolog/peer-session/canonical`, in Node and inside the bundled reducer. Inside the reducer three of them are written for an engine without a JIT (`sandbox-canonical.ts`): hex goes four bytes at a time, and SHA-256 is `chronolog:crypto`'s, which is the same Chronolog function in Node, a page's Worker and workerd. The binding pins that builtin, as it does for signatures. A host without it cannot load the program and so has no outcome at all; there is no other hash to fall back to. An answer that is no digest is a host fault, never a refusal. A wrong digest gives that host another tables root than everyone else. The ledger keeps no copy of any Chronolog module.

---

## 3. Sovereign Domains

### 3.1 The domain record

The record is Chronolog's `DomainRecord`, re-exported by `packages/core/src/domains.ts`: `domain`, `topics`, `isDefaultDomain`, `lane`, `finality`, `privacy`, `factFuel` and `uses` (the names in the registry that the domain may load). The genesis states one for every domain. The log's authority domain changes its parts later, and Chronolog refuses what it cannot run. The ledger defines no record, carrier or validity rule of its own.

`createLedgerLog` (`packages/runtime/src/replica.ts`) makes a log with a domain for a ledger:

* its topics are `LEDGER_TOPICS`, names that end in `*`: every account, asset and contract is a topic of its own ([Spec 14](14-TOPICS.md)). A page puts the same into its own log with `ledgerPageTopics`;
* its `factFuel` is `LEDGER_FACT_FUEL`, which is what the dearest transaction of a checkable ledger counts;
* every way for members to order a ledger (`sequencer`, `crash-quorum`, `bft-qc`) is registered and among its `uses`, so a ledger that begins with one orderer can go over to a committee (§3.4);
* each domain names who makes it final. Who makes the authority domain final is a setting of its own (`authorityFinality`).

The ledger registers no interpreter: the one that runs `CRL` is a part of the ledger's module. Proof verifiers are entries of the kind `proof` in Chronolog's registry, and the ledger registers none ([Spec 06 §2.4](06-COMPOSITION-AND-MINIMAL-CORE.md)).

### 3.2 What runs

* **The ledger is one WebAssembly module, and Chronolog runs it as a batch program** (Chronolog's `docs/BATCH_PROGRAMS.md`, [Spec 11](11-BATCH-PROGRAMS.md)). `LedgerSession.bind` binds the module to the ledger's topics, with the genesis and the config. The binding names no state: the module makes the first one from the genesis on every device, and one that breaks its rules binds nothing (`BATCH_GENESIS_REFUSED`).
* **Any program that the log binds is run,** whoever wrote it. `LedgerSession` asks it by the interfaces it names, and `LEDGER_INTERFACE_UNKNOWN` says that it has none of ours. Roots and finality are right all the same.
* **Chronolog orders, folds and stores.** A replica is held by this process (`openLedger`) or by an app's page (`LedgerSession.on`). The state of a topic lies in Chronolog's state tree, whose root is the ledger's state commitment. What a replica lacks, state or program, it gets from its host or from linked peers.
* **Another program or config** is an act of the log's authority (`LedgerSession.change`). The state goes over as it is. A program that cannot read it does not come into force, and the one before goes on (`BATCH_PROGRAM_NOT_FOLLOWED`, [Spec 12](12-CHANGING-THE-PROGRAM.md)).
* **Whoever enters a transaction has signed it.** An entry in the log is signed by its author, so the intent carries a signature only for the other signers. `LedgerSession.author` says whose signature the entry gives. It is null on a checkable ledger, where somebody else judges a step and is not shown yet who signed the entry: there every signer signs the intent.
* **Nothing is entered in a person's name that they did not agree to.** `LedgerSession.submit` refuses a transaction that names this device as a signer, unless it is told which one its person approved (`LEDGER_NOT_APPROVED`). `Wallet` tells it after its review.
* **Results are provisional at once and count once they are final.** `submit` returns the provisional outcome, `accepted` or a code. `status(factId)` tells whether it is final, `readFinal` reads at the final cut, and `finalEffect` gives what a settled contract wrote to the outside. A provisional result can still change when something settles before it.
* **Checkpoints** are Chronolog's. `installLedgerCheckpoint` has an owner or admin sign the claim and starts a fresh replica from it. It names its state by the root, and the reader fetches the parts it looks at. Starting from one is believing whoever signed it.
* **A `SettlementQC` is evidence for others.** It says which state a weighted committee came to, and is checked offline ([Spec 06 §2–§3](06-COMPOSITION-AND-MINIMAL-CORE.md)). It never decides the finality of its own domain. Another ledger may act on a state it certifies (imports, Spec 06 §1.4).

**What a review in a page protects against.** The ledger's Worker file runs in the page's own origin, with the page's key. Its review shows what will be signed, and that protects a person from mistakes, not from the page: code that a page's author wrote can propose and approve by itself. So a page's key should own nothing and hold an allowance. The kernel counts every use against it, whoever drew the review, and however many devices the page's key has passed it on to (`packages/page/src/page.test.ts`). Two things stay outside: what people pay to the page's own key is the page's to spend, and a new device of the page needs an allowance passed on to it by somebody.

### 3.3 Finality by the entries' own times

On the `authored-order` lane entries count in the order of their authors' times, and signers close windows of time (Chronolog's `docs/FINALITY.md`). The authority domain of every log works like this, and so does a ledger with the presets `personal`, `team` and `market`.

* **A transaction's effective time** is the signed time of its entry. An entry that reaches the signers after its window closed is refused as `late`, and one dated too far ahead waits. A predicate with a deadline is exact on the author's clock, and that clock is trusted only as far as the window (`slackMs`). Contracts choose their deadlines with that margin.
* **Offline.** `decideAnchorFinality({logId, domain, policy, statements, facts})` in `packages/core/src/domains.ts` gives the decisions to somebody without a replica. It takes a policy that names its signers by key, and answers with people's ids, as Chronolog does everywhere: an id is the hash of a key.
* **The ledger knows nothing of the log's authority.** Neither roles nor members are told to the program. Who may do what in a ledger stands in the ledger.

### 3.4 Ledgers whose members agree on an order

On the `settled-sequence` lane the ledger's members put its entries into batches, one after another, and sign each batch. What is in a batch is final and stays where it is: nothing that comes later goes before it. Writes still show at once, as on the other lane. The lane is chosen when the log is made, with a preset of `packages/runtime/src/profiles.ts` spread into `createLedgerLog`:

| Preset | Who orders | It stops when | A member that lies can |
| :--- | :--- | :--- | :--- |
| `ordered(orderer)` | one service or device | that one is away | do anything the order allows: leave entries out, put one spend before another, tell two replicas different things |
| `replicated(members)`, 3 or more | most of the members (Raft) | half of them are away | the same |
| `consensus(members)`, 4 or more, with weights | members with more than two thirds of the weight (Malachite) | a third of the weight is away | nothing, while liars weigh less than a third in all |

No member can write a payment for somebody else on either lane, since every replica checks every signature and runs every transaction itself.

**Two keys.** Whoever orders has a device's key, by which the log knows them, and a second one that orders and does nothing else (`Orderer.orders`). A key that ordered and was replaced never comes back.

**Running a member.** `openLedger({orderingKey, signing})` takes that second key and a journal of all it signed. `takeSeat(ledger)` joins the committee and `runMember(ledger)` does what is due. The journal must outlast the process: a member that forgets could vote twice at one height, and then counts as a liar. A single orderer has no seat and settles by `runMember` alone.

**How long it takes.** A batch settles only entries dated before the authority domain's final cut, because a right taken away a moment ago must count. So `slackMs` of the authority domain (1 s in the presets, 0.4 s for one orderer) is a floor under every payment's time to final. `windowMs` says how long a payment has to reach the members. One that comes later is refused for good, so this is also how long a payer waits to be certain that a payment does not count. [COSTS.md](COSTS.md) has measured times.

**What is guaranteed, and what is not.** With liars below a third of the weight, two replicas never settle different things. With a third or more there can be two histories, each with a valid certificate, and an honest replica believes the one it saw first. No protocol of this kind can do better. What honest replicas get is evidence: as soon as they meet, each holds two certificates for one height, and whoever signed both is named. Then nothing more turns final for them until a step of the log says who orders now and which history goes on. A replica that had settled the other one must start again with an empty store.

**`LedgerSession.dispute()`** tells an app of this: which batch the histories part at, who signed both, and which entries this replica had shown as final and takes back, with their outcomes. Those are `provisional` again, and `readFinal` is `pending` with the reason `disputed`. There are no effects and no checkpoint meanwhile. It can only happen when a third or more of the weight lies; under `ordered` and `replicated`, one member is enough.

**Who governs is one thing, and who orders another.** The log keeps a list of the devices that sign for it (Chronolog's `docs/AUTHORITY_MODEL.md` §2.11), and only a step of the log changes that list or who orders.

* *A log of a group.* `market` and `consensus` make one with `governedBy(devices)`: more than two thirds of the devices, each person counted once, must agree to a step. They also sign the state's roots. From the act that binds the ledger on, they decide together about its program and rules, and about who enters, writes and leaves (`GATED` in `voters.ts`). Whoever made the log can do none of it alone.
* *A log of one owner.* With `ordered` and `replicated` the owner's keys make a step: two of the passkey, the recovery code and most of the owner's devices. An owner who has only one key can never replace a lost orderer. So a passkey or a recovery code belongs beside the device from the start.

**Changing them.** `changeVoters(registers, next, orders)` gives the parts of one step that lets new voters in, takes others out, and names who orders each domain. `LedgerSession.proposeStep` proposes it and `endorse` agrees to it. All of it comes into force together, so there is never a committee without its voters. The old members run on until a batch has settled under an authority cut past that step; from then on the new ones order. With vaults on other ledgers the order of the steps matters, and Spec 06 §1.4 gives it.

**When members are lost.** Without `keepers`, a ledger with one orderer ends with that orderer, since nobody else can close the log's authority. With two of them (a second machine, and a key the owner keeps offline) any two of the three close it, so another orderer can be named. A group can lose fewer than a third of its voters and orderers. In a ledger of two or three people one lost device can stop everything, and an app should say so when it is set up.

---

## 4. Chronolog Primitives the Ledger Consumes

| Primitive | In Chronolog 0.4.0 | Ledger use | Check |
| :--- | :--- | :--- | :--- |
| **Entries** | Signed with ML-DSA-65, dated by their authors, with an id each | One entry carries one transaction. Its author, id and time are what the kernel gets | `packages/runtime/src/ledger-session.test.ts` |
| **Batch programs** | `batchProgramOf`, `BATCH_LIMITS`, `LogSession.query`, `boundOf` | The ledger's module (§3.2) | `conformance/`: the module against the native kernel and Lean |
| **State tree** | Paths under the hashes of their steps, witnesses, private states with a key for each place (`docs/STATE_TREE.md`) | The ledger's state and all proofs of it: imports, checked steps. In Rust from the crate `chronolog-tree`; the paths are in `packages/core/src/places.ts` | `packages/runtime/src/tables.test.ts` |
| **Finality by times** | `AnchorBook`, `decideDomain`, `notaryPolicy`, `committeePolicy` | `personal`, `team`, `market`, and the authority domain of every log (§3.3) | `packages/runtime/src/profiles.test.ts` |
| **Agreed order** | The `settled-sequence` lane: `sequencerPolicy`, `crashQuorumPolicy`, `bftPolicy`, `joinCommittee`, `ProtocolStepJournal` | `ordered`, `replicated`, `consensus`, `runMember`, `takeSeat`, `dispute` (§3.4) | `packages/runtime/src/ordered-*.test.ts` |
| **Who signs for a log** | Lists that only steps change: `signers`, `signers_ask`, `signers_say` | `governedBy`, `changeVoters`, `proposeStep` (§3.4) | `packages/runtime/src/voters.test.ts` |
| **Private domains** | Epoch keys for the group's members | An encrypted ledger is the same ledger; its members read all of it | `packages/runtime/src/ledger-page.test.ts` |
| **Checkpoints** | A final state with its root; `signCheckpointClaim`, `installCheckpoints` | `exportCheckpoint`, `installLedgerCheckpoint` | `packages/runtime/src/ledger-session.test.ts` |
| **Records** | All that a log says, in one file | `exportRecord`, `replayRecord`: anybody runs a ledger again without having been a member | `packages/runtime/src/record.test.ts` |
| **Canonical CBOR, SHA-256, ML-DSA-65** | `@chronolog/peer-session/canonical` and the main entry | Under `encodeLedgerCbor` (§2.3); the module has its own in Rust | the golden vectors |

Not in Chronolog and not to be reintroduced: `ApplicationSpace`, `LogApplicationSpace`, `NotaryCut` / `VerifiedNotaryCut`, settlement RPCs, receipt-time order.

---

## 5. Upstream Asks

### 5.1 Open

1. **What the entry's seal shows of a step.** Whoever judges a step of a checkable ledger elsewhere has to see who signed the entry, and that they approved it. Until the input of a step carries that, signers sign the intent there (§3.2).
2. **No two batches of one time.** Two batches may carry one time, and then a vault cannot tell which of two states is later (Spec 06 §1.4).
3. **The `optimistic` and `zk-validity` verifiers** (Chronolog's `docs/SOVEREIGN_DOMAINS.md` §3).
4. **Replacing a lost voting key by its account** (Spec 10 §2). A step of the log replaces a device, and needs the others for it. What is missing is a recovery key for each account: it asks for the replacement, which counts after a wait, and any other device of the account can stop it meanwhile. A host's word about the account must not be enough.
5. **What the next batch must contain** (Spec 10 §8): a member's list beside its precommit, and the rule that checks it.

### 5.2 Closed

By 0.4.0: programs in WebAssembly that get bytes and give bytes, and say whose fault a stop was; programs and state from linked peers; closing the authority domain while others write; changing who makes the authority final, and who votes and orders, in one step; approvers that no single one can take out; entries that nobody can withdraw from an ordered domain. By 0.3.3: the `settled-sequence` lane. By 0.3.0: domain records in the genesis, weighted anchors, `verifyMLDSA65` over raw bytes.

---

## 6. Owner Decisions and Open Questions

Decided:

1. Consensus, privacy and registries are chosen per domain and declared in the authority domain (§3.1).
2. The ledger uses Chronolog's anchor finality, CBOR, and checkpoints directly. It keeps no fact log, fold engine, checkpoint format, settlement batch, settlement tracker, epoch rollover, consensus engine, settlement RPC, or hand-written signature, hash or CBOR code.
3. The interpreter registry and witnesses are kept, and proofs are Chronolog's (reversed 2026-12-23: the ledger's own registry of proof verifiers had no user; [Spec 01 §4](01-COMPUTATION-AND-EVIDENCE.md)).
4. A ledger is on the `authored-order` or the `settled-sequence` lane, as whoever makes its log chooses (§3.4). Replaces: authored order only, until upstream has the other lane.
5. **One state commitment.** The ledger's state lies in Chronolog's state tree, and the root over its topics is the commitment. The ledger keeps none of its own.
6. **Cuts and times, not heights (O2, landed in `78f8485`; Lean `8cfa5d5`).** Page logs have cuts and times. Every ledger field that counted heights is a cut or a time in author-time ms: `authorityCutMs` (intents, agreements, binding config), `validFromMs` / `validUntilMs` and `TemporalBound {validFromMs, expiresAtMs, expiresAtAuthorityCutMs}` (inclusive, against the fact's `effectiveTimeMs`; the authority-cut bound against the intent's `authorityCutMs`), `RevocationAnchor.minAuthorityCutMs`, `ConsumedMarker {txId, factId, authorTimeMs, object}`. Heights, epochs and batch indices are gone from ledger types.

Open:

1. CRL AST quotation in the Lean checker: now, or after the interpreter? Recommended: later.
2. Which parts of the ledger domain's record may rotate once it holds value. A ledger seals none of it by itself.
