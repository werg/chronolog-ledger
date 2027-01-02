# 00 — Chronolog Integration: Sovereign Domains and Upstream Asks

**Status:** Active foundational specification (2026-12-31). It states what the ledger takes from Chronolog, the clean boundary between both repositories, and what remains open upstream.
**Target upstream:** `@chronolog/peer-session` as every `package.json` pins it (0.21.2). One thing is copied: `crates/core/tree` is Chronolog's crate `chronolog-tree` word for word (`crates/core/SOURCE.md`), so that the module has the same bytes on every computer. Nobody changes it here.
**Design:** Chronolog's `docs/BATCH_PROGRAMS.md`, `docs/STATE_TREE.md`, `docs/SOVEREIGN_DOMAINS.md` and `docs/FINALITY.md`. Steps of that design that Chronolog does not run yet are upstream asks in §5.

---

## 1. Purpose and Firm Invariants

`chronolog-ledger` is a downstream repository on top of Chronolog:

* **Path A (architecture):** Chronolog is the distributed computing runtime. Each computation declares and verifies the agreement, availability, disclosure and computational evidence it needs.
* **Path B (economic core):** what people have lies in balances of accounts, and conditions or multi-party authority live in accounts under WebAssembly programs such as `terms` and `account` ([Spec 03](03-RESOURCES-AND-AUTHORITY.md), [Spec 04](04-PROGRAMS.md)). One transaction moves all of it or nothing, and the money book itself checks that nothing is made or lost. A ledger is a domain of a log whose topic is bound to the ledger's rules (`crates/rules`), with the money book (`crates/book`) below them and each contract below that, all WebAssembly modules (§3.2).
* **Path C (deployment):** a public settlement hub, built from the same shown rows and the same finality as everything else.

Nothing is publicly launched. Breaking changes are preferred to compatibility shims, and there is one way of doing each thing. Keeping a function does not justify keeping the infrastructure it used to run on.

### Firm invariants

1. **Apps never wait for finality in normal paths.** A write is folded locally and shown at once; peers see it when it arrives. Finality is opt-in: `op.finalized()`, `app.whenFinal(domain)`, `session.queryFinal(domain, topic, input)` and `factStatus`. A ledger settlement, such as an escrow payout exported to an outsider or an offline verifier's check, is one such opt-in. Ordinary ledger flows, examples and templates do not wait. A later `late` refusal is handled as an ordinary rejection.
2. **No dependency on a trusted notary.** Finality comes from the verifier each domain declares (§3). A Tendriller page uses the host's debounced notary by default (`notaryPolicy(hostKey)`), but neither Chronolog nor the ledger depends on it.
3. **Pages are peer-to-peer on Chronolog primitives.** Entries and votes travel over Chronolog's own links and its service. The ledger adds no host-relayed data path and no settlement RPC.
4. **Chronolog code is used, not re-implemented.** Finality (`notaryPolicy`, `committeePolicy`, `SettlementPolicy`, votes and closings), the finality certificate, state trees and proofs, canonical CBOR, checkpoints and running a program come from Chronolog (§3–§4). The ledger keeps its own code only for what Chronolog does not have: rows and contracts, the kernel, imports between ledgers and what a committee signs.
5. **Pure post-quantum baseline:** ML-DSA-65 (FIPS 204), ML-KEM-768 (FIPS 203) and SHA-256. ML-DSA-65 is Chronolog's zero-import wasm module (`mldsa65.wasm`), loaded from Chronolog's package. SHA-256 is the one that package exports. The ledger has no hand-written signature, hash or CBOR code.
6. **Tier-1 determinism:** verification, folding and proof verification give bit-identical results across Node.js, browsers and `workerd`, with no host-native addons on the verification path.
7. **Device faults never decide facts.** A failed host call or an answer that no host sends is thrown, or is a `fault` of the program ([Spec 11 §2](11-BATCH-PROGRAMS.md)). It is never turned into a refusal. Missing content during a fold is Chronolog's to handle.
8. **Proofs are Chronolog's, and are developed there.** A proof system is a verifier in the log's registry (an entry of the kind `proof`), never a second path of the ledger's own. What is laid out so that a proof stays small and cheap is Chronolog's `docs/PROOFS_BY_DESIGN.md`.

---

## 2. Schema Ownership, Hashing and Ledger CBOR

Every canonical type has exactly one owning specification; the others import it. No format is frozen before the first public release.

### 2.1 Single-owner schema registry

| Owning spec | Types and schemas owned |
| :--- | :--- |
| **Spec 00** | `principalId`, the hash preimage registry (§2.2), the Strict Ledger CBOR profile (§2.3), the ledger's registration and `AnchorPolicy` (§3; the domain record is Chronolog's), the Chronolog primitives the ledger consumes (§4) and the upstream asks (§5). |
| **Spec 01** | No format. The questions a reader keeps apart, and the ways to believe a state. |
| **Spec 02** | The shared types of its §2, and the ordering lanes as the ledger uses them. |
| **Spec 03** | Assets (`ResourceDescriptor`) and their ids, accounts and theirs (`First`), balances, marks, statements, the contents of the tables, the entry in its layers (`Payload`, `Own`, `BookInput`, `Deal`), the stages and their codes, prices of work. |
| **Spec 04** | What an ask names, the question a program gets, its answer, the words that a module has for its own inputs, and the contracts there are. |
| **Spec 05** | How the tables lie in a state tree for each topic, the ledger's root, the genesis, the config, what can be read and shown. |
| **Spec 06** | How the ledger reads the rows Chronolog shows it of another log, and the bridge. |
| **Spec 07** | `BookOf`, claims about steps and their evidence, and the checked vault (`watch`). |
| **Spec 11** | The batch-program messages between Chronolog's runner, the rules, the money book and contracts. |
| **Spec 12** | Program upgrade rules, `adopts` / `adopt`, and `rules` hash binding. |
| **Spec 13** | Freeze records, `once` expiry conventions, and personal accounts. |
| **Spec 14** | Topic names and concurrency/ordering modes (`read`, `write`, `add`, `spend`, `fixed`). |
| **Spec 17** | `terms` (`Terms`, `Form`, `TermsAsk`, `Kept`) and contract laws. |
| **Spec 18** | Canonical `reviewIntent`, `forSigners`, and `maxGives` end-to-end properties. |
| **Spec 21** | What stands in the topic of the releases of other apps for a page: `Offered`. |
| **Spec 22** | Autonomous agent economy schemas: `AgentConstitution`, `AgentState`, `AgentSubtask`, `SubtaskVerdict`, `AgentWish`. |
| **Spec 23** | The market for computation: its terms (`Market`), what somebody offers and is known for (`Exec`), `Job`, and its wishes. What a run is, its request, box, output and the 40 bytes that are claimed of it are Chronolog's (`packages/derivations/src/runs.ts`). |
| **Spec 25** | Application blueprint (examples layer, `crates/examples/benchmark`): `BenchmarkHubConfig`, `BenchmarkRecord`, `EvalSubmission`, `ZkScoreStatement`, `SaltedWasiJournalBridge`, `ResearchLineageNode`, `BenchmarkWish`. |
| **Spec 26** | Confidential rows, anti-MEV batch auctions & solver competition schemas: `HiddenRowCommitment`, `ConfidentialTransferEnvelope`, `AuctionRound`, `BidSlot`, `SolverJob`, `SolverWish`, `SolverAuctionWish`. |
| **Spec 27** | Draft, not built: private value messages between logs. Sealed offers are the contracts of Spec 26: `MlKem768EnvelopeMetadata`, `PrivateCrossLogMessage`, `PrivateCrossLogClaim`. |
| **Spec 28** | Until they are built, and then the spec that each belongs to: the share of a person, the rows of `hidden`. |
| **Spec 31** | Identity tree admission contract schemas (`crates/contracts/admission`): `Opening`, `Config`, `TreeState`, `MoneyState`, `ClosingState`, `EndedState`, `ImportState`, `FounderOffer`, `DecisionStatus`, `SetEntry`, `Place`, `CaseRecord`, `ShownVerdict`, `ShownFirstDecision`, `ShownInspect`, `ShownPay`, `ConfigPatch`, `DecisionWhat`, `ShownDecision`, `Wish`, and its refusal codes and hash preimages. |
| **Spec 32** | Paid standing tasks (`crates/contracts/tasks`): `Terms`, `Exec`, `Seat`, `MayPay`, `Spent`, `Deal`, `Beat`, `Asked`, `Item`, `Line`, `Opening`, `Wish`, and its refusal codes and hash preimages. The leaf, the act's hash and the beat's file are Chronolog's. |

### 2.2 Hash preimage registry

Every ledger digest is a `prefixedHash` (`packages/core/src/ids.ts`, over Chronolog's SHA-256), but for those that name another form here.

* **State trees** are Chronolog's, one for each topic, and the ledger adds no tree hash of its own ([Spec 05 §2](05-AUTHENTICATED-STATE-AND-WITNESSES.md)). `formal/lean/ChronologLedger/StateTree.lean` computes the same roots.
* **ASCII-prefixed `prefixedHash(tag, ...parts)`** = `SHA-256(asciiTag ‖ parts)`. It is identical in Lean 4, Rust `no_std` and TypeScript. Every variable-length field is length-framed or self-delimiting CBOR, and the tags are prefix-free.
  * `principalId` = `SHA-256("chronolog/principal/v2" ‖ CBOR(["ml-dsa-65", mldsa65PublicKey[1952]]))`, as in Chronolog. The scheme is in it, so a key of another scheme is somebody else.
  * *Accounts:* `accountId` = `chronolog-ledger/account` over `CBOR(First)`, the program, salt and input that an account with a program begins with ([Spec 03 §1.2](03-RESOURCES-AND-AUTHORITY.md)). A genesis stands for a transaction under `chronolog-ledger/genesis/v1`, over the log and the domain.
  * *Assets:* a `ResourceId` uses `chronolog-ledger/asset/v1` over the whole definition; `chronolog-ledger/asset-principal/v2` over it names who gives and takes back what there is of it, and `chronolog-ledger/unit/v1` a unit of a collection.
  * *What is signed:* `txId` uses `chronolog-ledger/tx/v3` over the hash of the deal and that of what the rules are told, `planId` `chronolog-ledger/plan/v2` over the same without signers, statements and what is shown, `sigPayload` `chronolog-ledger/tx-sig/v1`. A statement's type and digest use `chronolog-ledger/{statement-type,statement}/v1`.
  * Domain records, registry entries and settlement policies are Chronolog's (§3); the ledger has no format for any of them.
  * Another ledger's book, its steps and claims use `chronolog-ledger/{book-of,steps,carried}/v1` and `chronolog-ledger/{step-input,step}/v2` (`packages/core/src/watch.ts`, [Spec 07 §3.1](07-DISPUTES.md)); a ledger's rules `chronolog-ledger/rules/v1`.
* **Signed messages.** Whoever signs the entry in the log has signed the transaction in it (Spec 03 §2.1). Every other signer signs the 32 raw bytes of `sigPayload`, and each signer of a statement the 32 raw bytes of its digest, under Chronolog's ML-DSA context. An entry names signers by the ids of their keys and carries no key: `submit(transition, { commandId, keys })` hands over the whole keys of those who signed, and the session keeps the ones it lacks. The Lean-parity fixtures sign the same bytes with a SHA-256 test double.
* **Chronolog's own preimages** (§4): an entry and its id, a vote, and the FIPS 204 ML-DSA context `chronolog/ML-DSA-65/v1`. The ledger computes none of them itself.
* A program's name (`contentRef`) is Chronolog's content address of its bytes: SHA-256 under the tag `chronolog/cas/v1` with its length in front, over the CBOR node `[bytes, []]`, never the bare hash of the bytes.

### 2.3 Strict Ledger CBOR profile

Ledger canonical structures (`Payload`, `Deal`, rows and what else the tables hold, questions and answers) are encoded by `encodeLedgerCbor`, a closed profile on top of Chronolog's canonical CBOR encoder (`encodeCanonicalCbor`, `assertCanonicalCbor`):

* RFC 8949 deterministic CBOR: definite lengths, shortest integer heads, unique map keys in bytewise order of their encodings, and a re-encode equality check on decode. Maximum depth 32. Map keys are texts only, so their order is: shorter ones first, then by their bytes. A byte order mark in a text is a character like any other. One transition, statement or piece of evidence takes at most 1 MiB (1,048,576 bytes), and what holds many of them 16 MiB. Anything larger does not decode (`codec:invalid_cbor`). A genesis is one such value of at most 16 MiB, but it travels in the entry that binds the ledger, which Chronolog takes up to 2 MiB, and its rows are hex there: less than 1 MiB of rows gets through today. `LedgerSession.bind` refuses a larger one before it is signed (`LEDGER_GENESIS_TOO_LARGE`).
* No floats, simple values other than `false`, `true` and `null`, negative integers or tags.
* Every `U64` decodes to `bigint`. Every `U256` is `bstr(32)`, unsigned big-endian.
* `PrincipalId`, digests and the ids of assets, accounts and rows are `bstr(32)`. An ML-DSA-65 key is `bstr(1952)` and a signature is `bstr(3309)`.

`encodeCanonicalCbor`, `assertCanonicalCbor`, SHA-256 and the byte helpers come from `@chronolog/peer-session/canonical`, in Node and in a page. The module has its own in Rust.

---

## 3. Sovereign Domains

### 3.1 The domain record

The topics of a log are one tree, and each can set something for itself and what is below it (Chronolog's [`TOPIC_TREE.md`](../../../chronolog/docs/TOPIC_TREE.md), `TopicOptions`): `order` (who makes it final, and how), `readers`, `authorTime`, `limits`, `allows` (the names in the registry that may be loaded there) and `rulesMs`. A topic that sets an order or readers begins a **domain**, a history and a state of its own, called by the topic's name. The genesis states what the topics of a log set at its beginning. The log's rules change it later, or begin another domain, and Chronolog refuses what it cannot run. The ledger defines no record, carrier or validity rule of its own.

A ledger is a domain at any topic, `ledger` unless somebody says otherwise, so one log can have several. Its **domain id** is that topic's name ([Spec 05](05-AUTHENTICATED-STATE-AND-WITNESSES.md)). `ledgerSettings(order)` (`packages/runtime/src/topics.ts`) is what its topic sets, in the log of a page as in any other, and `createLedgerLog` (`replica.ts`) makes a log with one:

* its rules program is bound to the ledger's topics (`ledger/frozen/*`, `ledger/book`, `ledger/book/*/*`, `ledger/book/*/*/*/*` — `ledgerTopics`): every account, asset, supply, freeze and contract is a topic of its own ([Spec 14](14-TOPICS.md)). The rules bind `book` below them and the book binds each contract below `book/state/<id>`. Each program knows its topics by the part after its own place, and whoever shows a row names the topic in full (e.g. `ledger/book/account/<id>`);
* its limit of work for one entry is `LEDGER_FACT_FUEL`, the most that Chronolog's runner lets any entry take;
* every way for members to order a ledger (`sequencer`, `crash-quorum`, `bft-qc`) is registered and among what it `allows`, so a ledger that begins with one orderer can go over to a committee (§3.4);
* each domain names who makes it final. Who makes the authority domain final is a setting of its own (`authorityFinality`).

The ledger registers no interpreter: its module runs the contracts, which are WebAssembly themselves ([Spec 04](04-PROGRAMS.md)). Proof verifiers are entries of the kind `proof` in Chronolog's registry, and the ledger registers none.

### 3.2 What runs

* **The ledger is three layers of WebAssembly programs, and Chronolog runs them as batch programs** (Chronolog's `docs/BATCH_PROGRAMS.md`, [Spec 11](11-BATCH-PROGRAMS.md)): the ledger's rules (`crates/rules`) at the domain's topic, the money book (`crates/book`) below them at `book`, and each contract (`crates/contracts`) below the book at `book/state/<id>`. `LedgerSession.bind` binds the rules module to the ledger's topics, with the genesis and the config. The binding names no state: the rules and book make the first state from the genesis on every device, and one that breaks their rules binds nothing (`BATCH_GENESIS_REFUSED`).
* **Any program that the log binds is run,** whoever wrote it. `LedgerSession` asks it by the interfaces it names, and `LEDGER_INTERFACE_UNKNOWN` says that it has none of ours. Roots and finality are right all the same.
* **Chronolog orders, folds and stores.** A replica is held by this process (`openLedger`) or by an app's page (`LedgerSession.on`). The state of a topic lies in Chronolog's state tree, whose root is the ledger's state commitment. What a replica lacks, state or program, it gets from its host or from linked peers.
* **Another program or config** is an act of the log's authority (`LedgerSession.change`). The state goes over as it is. A program that cannot read it does not come into force, and the one before goes on (`BATCH_PROGRAM_NOT_FOLLOWED`, [Spec 12](12-CHANGING-THE-PROGRAM.md)).
* **Whoever enters a transaction has signed it.** An entry in the log is signed by its author, so the intent carries a signature only for the other signers. `LedgerSession.author` says whose signature the entry gives. So on every ledger, also on one whose steps others check: a step that is shown brings its entry (Spec 07 §3.1.1).
* **Nothing is entered in a person's name that they did not agree to.** `LedgerSession.submit` refuses a transaction that names this device as a signer, unless it is told which one its person approved (`LEDGER_NOT_APPROVED`). `Wallet` tells it after its review.
* **Results are provisional at once and count once they are final.** `submit` returns the provisional outcome, `accepted` or a code. `status(factId)` tells whether it is final, and `readFinal` reads at the final cut, for instance the row in which a contract says whom it paid. A provisional result can still change when something settles before it.
* **Checkpoints** are Chronolog's. `installLedgerCheckpoint` has those who sign the log's states say what the state is (its owner by default, or as many of a group as have to) and starts a fresh replica from it. It names its state by the root, and the reader fetches the parts it looks at. Starting from one is believing whoever signed it.
* **A signed state is evidence for others.** Whoever has a source for this log checks the rows it is shown under it, offline too (Chronolog's `checkShown`, [Spec 06 §1](06-COMPOSITION-AND-MINIMAL-CORE.md)).

**What a review in a page protects against.** The ledger's Worker file runs in the page's own origin, with the page's key. Its review shows what will be signed, and that protects a person from mistakes, not from the page: code that a page's author wrote can propose and approve by itself. So a page's key should own nothing and hold an allowance. The account's contract counts every use against it, whoever drew the review, and however many devices the page's key has passed it on to (`packages/page/src/page.test.ts`). What is above the allowance the person's own key signs in Chronolog's approval window, on an origin that the page can't reach (`LedgerClient.approveIn`, `transactionKind`): it shows the transaction from its bytes, and takes a passkey for each. Two things stay outside: what people pay to the page's own key is the page's to spend, and a new device of the page needs an allowance passed on to it by somebody.

### 3.3 Finality by the entries' own times

On the `authored-order` lane entries count in the order of their authors' times, and signers close their time behind them (Chronolog's `docs/FINALITY.md`). The authority domain of every log works like this, and so does a ledger with the preset `members`, whether those who are there validate it, a `committee`, `one` machine or the `owners`.

**What goes out of a ledger.** A contract writes what it has decided into a row of its own state, and whoever is to act on that reads the row in the final state. So the ledger names no effects, and a transaction has no second part for them. Once Chronolog runs jobs from such rows, a payout to the outside is one.

* **A transaction's effective time** is the signed time of its entry. One dated in a time that the signers have closed is refused as `late`, and one dated too far ahead waits. A contract with a deadline is exact on the author's clock, and how far that can be set back depends on what is closed: about a second while the ledger is in use, and any time since the last entry where nobody writes ([Spec 02 §1.1](02-TEMPORAL-SEMANTICS.md)).
* **Without a replica.** Somebody outside checks what the members certified, which is a final state (`checkShown`). Or they run the ledger's record and believe nobody (`replayRecord`).
* **The log's authority decides nothing in the ledger.** Who may do what there stands in the ledger, and the program is told of no roles. It isn't told of the log's members either.

### 3.4 Ledgers whose members agree on an order

On the `settled-sequence` lane the ledger's members put its entries into batches, one after another, and sign each batch. What is in a batch is final and stays where it is: nothing that comes later goes before it. Writes still show at once, as on the other lane. The lane is chosen when the log is made, with a preset of `packages/runtime/src/profiles.ts` spread into `createLedgerLog`:

| Preset | Who orders | It stops when | A member that lies can |
| :--- | :--- | :--- | :--- |
| `agreed([orderer])` | one service or device | that one is away | do anything the order allows: leave entries out, put one spend before another, tell two replicas different things |
| `agreed(members, { mayLie: false })`, 3 or more | most of the members (Raft) | half of them are away | the same |
| `agreed(members)`, 4 or more, with weights | members with more than two thirds of the weight (Malachite) | a third of the weight is away | nothing, while liars weigh less than a third in all |

No member can write a payment for somebody else on either lane, since every replica checks every signature and runs every transaction itself.

**Two keys.** Whoever orders has a device's key, by which the log knows them, and a second one that orders and does nothing else (`Orderer.orders`). A key that ordered and was replaced never comes back.

**Running a member.** `openLedger({orderingKey, signing})` takes that second key and a journal of all it signed. `takeSeat(ledger)` joins the committee and `runMember(ledger)` does what is due. The journal must outlast the process: a member that forgets could vote twice at one height, and then counts as a liar. A single orderer has no seat and settles by `runMember` alone.

**How long it takes.** A batch settles only entries dated before the authority domain's final cut, because a right taken away a moment ago must count. The members close it `quietMs` after the last change they heard of (0.5 s in the presets, 0.25 s for one orderer), which is a floor under every payment's time to final. `windowMs` says how long a payment has to reach the members. One that comes later is refused for good, so this is also how long a payer waits to be certain that a payment does not count. [COSTS.md](COSTS.md) has measured times.

**What is guaranteed, and what is not.** With liars below a third of the weight, two replicas never settle different things. With a third or more there can be two histories, each with a valid certificate, and an honest replica believes the one it saw first. No protocol of this kind can do better. What honest replicas get is evidence: as soon as they meet, each holds two certificates for one height, and whoever signed both is named. Then nothing more turns final for them until a step of the log says who orders now and which history goes on. A replica that had settled the other one goes over to it by itself, or, where that has been final there for longer than the log's waiting time (a week by default), once its person says so (`session.followOrderer`). What falls away is entered again where it still counts.

**`LedgerSession.dispute()`** tells an app of this: which batch the histories part at, who signed both, and which entries this replica had shown as final and takes back, with their outcomes. Those are `provisional` again, and `readFinal` is `pending` with the reason `disputed`. There is no certified state and no checkpoint meanwhile. It can only happen when a third or more of the weight lies; where one machine orders alone or `mayLie` is false, one member is enough.

**`LedgerSession.stopped`** says what this replica itself stopped at: a fault of the device, or content or a key it lacks. What comes after it stays `provisional` here although the others settled it, so an app tells its person. A page's `status()` has it too.

**Who governs is one thing, and who orders another.** The log keeps a list of the devices that sign for it (Chronolog's `docs/AUTHORITY_MODEL.md` §2.11), and only a step of the log changes that list or who orders.

* *A log of a group.* `members({ committee })` and `agreed(members)` make one with `governedBy(devices)`: more than two thirds of the devices, each person counted once, must agree to a step. They also sign the state's roots. From the act that binds the ledger on, they decide together about its program and rules, and about who enters, writes and leaves (`GATED` in `voters.ts`). Whoever made the log can do none of it alone.
* *A log of one owner.* With `agreed` under one machine or `mayLie: false` the owner's keys make a step: two of the passkey, the recovery code and most of the owner's devices. An owner who has only one key can never replace a lost orderer. So a passkey or a recovery code belongs beside the device from the start.

**Changing them.** `changeVoters(registers, next, orders)` gives the parts of one step that lets new voters in, takes others out, and names who orders each domain. `LedgerSession.proposeStep` proposes it and `endorse` agrees to it. All of it comes into force together, so there is never a committee without its voters. The old members run on until a batch has settled under an authority cut past that step; from then on the new ones order. With vaults on other ledgers the order of the steps matters, and Spec 06 §2.5 gives it.

**When members are lost.** Without `keepers`, a ledger with one orderer ends with that orderer, since nobody else can close the log's authority. With two of them (a second machine, and a key the owner keeps offline) any two of the three close it, so another orderer can be named. A group can lose fewer than a third of its voters and orderers. In a ledger of two or three people one lost device can stop everything, and an app should say so when it is set up.

---

## 4. Chronolog Primitives the Ledger Consumes

| Primitive | In Chronolog 0.21.2 | Ledger use | Check |
| :--- | :--- | :--- | :--- |
| **Entries** | Signed with ML-DSA-65, dated by their authors, with an id each | One entry carries one transaction. Its author, id and time are what the kernel gets | `packages/runtime/src/ledger-session.test.ts` |
| **Batch programs** | Programs below programs, `BATCH_LIMITS`, `LogSession.query`, `boundOf` | The ledger's rules, book and contracts (§3.2) | `conformance/`: the modules against the same Rust on plain rows and Lean |
| **State tree** | Paths under the hashes of their steps, witnesses, private states with a key for each place (`docs/STATE_TREE.md`) | The ledger's state and all proofs of it: rows shown to others, checked steps. In Rust from the crate `chronolog-tree`; the paths are in `packages/core/src/places.ts` | `packages/runtime/src/tables.test.ts` |
| **Finality by times** | Votes on entries, and closings that voters agree on; `notaryPolicy`, `committeePolicy`, whoever is there (`present`) | `members`, and the authority domain of every log (§3.3) | `packages/runtime/src/profiles.test.ts` |
| **Agreed order** | The `settled-sequence` lane: `sequencerPolicy`, `crashQuorumPolicy`, `bftPolicy`, `joinCommittee`, `ProtocolStepJournal` | `agreed`, `runMember`, `takeSeat`, `dispute` (§3.4) | `packages/runtime/src/ordered-*.test.ts` |
| **Who signs for a log** | Lists that only steps change: `signers`, `signers_ask`, `signers_say` | `governedBy`, `changeVoters`, `proposeStep` (§3.4) | `packages/runtime/src/voters.test.ts` |
| **Private domains** | Epoch keys for the group's members | An encrypted ledger is the same ledger; its members read all of it | `packages/runtime/src/ledger-page.test.ts` |
| **Checkpoints** | A final state with its root; `signCheckpoint`, `installCheckpoints` | `exportCheckpoint`, `installLedgerCheckpoint` | `packages/runtime/src/ledger-session.test.ts` |
| **Records** | All that a log says, in one file | `exportRecord`, `replayRecord`: anybody runs a public ledger again without having been a member | `packages/runtime/src/record.test.ts` |
| **Canonical CBOR, SHA-256, ML-DSA-65** | `@chronolog/peer-session/canonical` and the main entry | Under `encodeLedgerCbor` (§2.3); the module has its own in Rust | the golden vectors |

Not in Chronolog and not to be reintroduced: `ApplicationSpace`, `LogApplicationSpace`, `NotaryCut` / `VerifiedNotaryCut`, settlement RPCs, receipt-time order, legacy `chronolog/accounts`.

### 4.1 What belongs where

A ledger is one use of Chronolog. Whatever a log without money needs too is Chronolog's: logs and entries, order, finality, seats and their journals, identity, storage, proofs of runs, receipts of where something comes from, trees, checkpoints and cryptography. The ledger has what is about value alone: balances, accounts and their words, contracts and what they may give, the laws of conservation, and the contracts of the kit. If a piece of the first kind turns up here, it moves there and is used from a release.

---

## 5. Upstream Asks

### 5.1 Open

1. **Replacing a lost voting key by its account** (Spec 10 §2). A step of the log replaces a device, and needs the others for it. What is missing is a recovery key for each account: it asks for the replacement, which counts after a wait, and any other device of the account can stop it meanwhile. A host's word about the account must not be enough.
2. **Sealed entries for member consensus,** so that nobody can act on what somebody else has written before its place is certain, in one step. In two steps the contracts of Spec 26 do it, with something to lose for whoever doesn't open what they sealed. For one step the members need a key in parts for each window (Spec 27 §2.2).
3. **Vector instructions for contracts.** Chronolog's sandbox takes no SIMD at all. The ones that aren't relaxed give the same bits everywhere once a "not a number" is made the same, so they could be let in.
4. **Votes by tag on ordinary pages** (`docs/FINALITY.md` there): with few signers each closing still carries a signature. Put off on 2026-12-24, and open whether it matters.
5. **Entries that no carrier signs** (`NATIVE.md` row 8): allowing a batch program to authorize an entry solely from its inner multi-signer intent bytes without double-signing the outer log entry carrier.

### 5.2 Closed

* **By 0.8.0:** a member without a share or money can't fill a log with entries that are refused for nothing. Their entries are kept without a trial as long as no more than 256 of one day came to nothing; past that each is tried first, as a stranger's is (Chronolog's `docs/BATCH_PROGRAMS.md`, "What members send"). In a private domain the devices keep theirs out just the same, and the service, which can't tell there which entries are for a program, holds a member back by the log's `ingressRateLimit` alone.
* **By 0.7.2:** batches of rising times, so of two states it is always clear which is later (Spec 06 §2.2); the place of a program (log, domain, creator) told at `start` and `run`; taking over a state from an earlier program in bounded steps (`adopt`); what a domain shows to others (`exports`, `outbox`, Chronolog's `docs/CROSS_DOMAIN.md`).
* **Removed upstream in 0.20.0:** Chronolog removed its unreleased `browser-seat` prototype; the ledger never depended on it. The `optimistic` and `zk-validity` verifiers are not used here either.
* **Not needed:** lists that force entries in. With all members ordering by themselves nobody can leave an entry out.
* **By 0.5.0:** whose rows a domain's programs get is said in the log's authority. Until then the owner of a ledger that its voters govern could, alone, point a vault at signers of their own.
* **By 0.4.0:** programs in WebAssembly that get bytes and give bytes, and say whose fault a stop was; programs and state from linked peers; closing the authority domain while others write; changing who makes the authority final, and who votes and orders, in one step; approvers that no single one can take out; entries that nobody can withdraw from an ordered domain.
* **By 0.3.3:** the `settled-sequence` lane.
* **By 0.3.0:** domain records in the genesis, weighted anchors, `verifyMLDSA65` over raw bytes.

---

## 6. Owner Decisions and Open Questions

Decided:

1. Consensus, privacy and registries are chosen per domain and declared in the authority domain (§3.1).
2. The ledger uses Chronolog's finality, CBOR, and checkpoints directly. It keeps no log of its own, fold engine, checkpoint format, settlement batch, settlement tracker, epoch rollover, consensus engine, settlement RPC, or hand-written signature, hash or CBOR code.
3. The ledger registers no interpreter and no proof system. Contracts are programs that its module runs, and proofs are Chronolog's.
4. A ledger is on the `authored-order` or the `settled-sequence` lane, as whoever makes its log chooses (§3.4). Replaces: authored order only, until upstream has the other lane.
5. **One state commitment.** The ledger's state lies in Chronolog's state tree, and the root over its topics is the commitment. The ledger keeps none of its own.
6. **Times, not heights.** Every limit in a ledger is a time in the authors' milliseconds, and a state shown of another ledger says up to which one it has everything. No ledger type has a height, an epoch or the number of a batch.
7. **Inclusion.** Where the members order by themselves nobody proposes a batch, so nobody can leave something out of one, and lists of what has to be in it are not needed there. Where a committee orders, they are an option, designed and not built ([Spec 10 §8](10-MEMBER-CONSENSUS.md)). Sealed entries for members who order by themselves are open (§5.1).

Open:

1. Which parts of the ledger domain's record may rotate once it holds value. A ledger seals none of it by itself.
2. **What the first drafts had and no spec has taken up:** a market for fees, sealed entries for flat member consensus (§5.1), rollups, and one public main net with a constitution. The drafts lay in `docs/candidates` up to commit `498f120`. Stake was turned down (Spec 10 §1), FOCIL is unnecessary under flat member consensus, and proof systems are Chronolog's.
