# 05 — Authenticated State & Stateless Witnesses

**Status:** Active foundational specification; tables and witnesses revised 2026-12-22 for the kernel without modules.
**Central question:** *What must a verifier possess to validate a ledger transition without the full ledger state?*
**Upstream dependencies:** Chronolog's `chronolog:prolly` builtin and the prolly code of `@chronolog/peer-session` 0.3.2 (chunker, tree, `chronolog-prolly-proof/v1` proofs, `verifyProllyProof`). Node imports it from the package, so both backings run the same code.
**Companion specs:** [00](00-CHRONOLOG-REFACTORS.md) · [01](01-COMPUTATION-AND-EVIDENCE.md) · [02](02-TEMPORAL-SEMANTICS.md) · [03](03-RESOURCES-AND-AUTHORITY.md) · [04](04-EXECUTABLE-TRANSITION-SEMANTICS.md) · [06](06-COMPOSITION-AND-MINIMAL-CORE.md)

> **Ownership ([Spec 00 §2.1](00-CHRONOLOG-REFACTORS.md)):**
> * **This specification owns:** the ledger topic's storage (`LedgerStateJson`, `packages/ledger-program/src/state.ts`), the ledger tables tree (its keys, values, domain, chunker and encoding), the ledger state commitment (the tables root), how a row is opened, and what a witness holds (`packages/ledger-program/src/{witness-tables,judge}.ts`).
> * **Imported:** `principalId`, the hash preimage registry and Strict Ledger CBOR from [Spec 00 §2](00-CHRONOLOG-REFACTORS.md). Checkpoints are Chronolog's ([Spec 02 §5.1](02-TEMPORAL-SEMANTICS.md)). `U256` (`bstr(32)` unsigned big-endian), `OwnershipGuard`, `VersionedObject`, `ResourceDescriptor`, `SupplyRecord`, `GrantRecord`, `ConsumedMarker`, `IntentBody`, `TransitionIntent` and the kernel's stages from [Spec 03](03-RESOURCES-AND-AUTHORITY.md). `BatchContext` and `executeTransition` from the kernel (`packages/ledger-program/src/kernel.ts`). The golden vectors (11) from [Spec 06 §5](06-COMPOSITION-AND-MINIMAL-CORE.md).
>
> **Non-frozen notice:** wire tags and domain separators here are working identifiers until the independent Lean 4 and TypeScript evaluators pass all 11 golden conformance vectors ([Spec 06 §5](06-COMPOSITION-AND-MINIMAL-CORE.md)).

> **Will change with [Spec 13](13-people.md)** (persons and their devices, a transaction's new form, its price, freezing by asset): its §16 lists what in this page. That is written in here when the Rust rules, which are made for it, replace the TypeScript ones.

---

## 1. Scope

On a page log, Chronolog owns order, heads, finality and the log's state root. The ledger owns one topic's content: a small JSON state that names the root of one Chronolog prolly tree holding all twelve ledger tables (§2). That root is the ledger state commitment. There is one commitment chain, checkpoint `stateRoot` → topic state → tables root → entry. A witness is the CAS nodes some reads of the tables touch, the predicate programs among them, so a verifier holding only the pre-state root can re-run the kernel and recompute the post-state root (§3).

---

## 2. Ledger State and the Tables Tree

### 2.1 Storage: `LedgerStateJson`

The ledger topic's state is small JSON (the page-log fold carries no bigint or bytes):

```ts
export interface LedgerStateJson {
  readonly format: 'chronolog-ledger-state/v3'
  /** The tables root (§2.3), 'cas:sha256-<64 lowercase hex>'. */
  readonly tables: string
  /** Entries not yet in the tree (key -> value hex): a binding's initial state carries its genesis here. */
  readonly pending?: Readonly<Record<string, string>>
}
```

There is no height: a transition's position is its fact's `(authorTime, factId)`. The JSON therefore never grows. The closed `chronolog/effects` program reads an effect intention through the ledger's `intention` query, which looks it up in the tree. Chronolog's checkpoint `stateRoot` commits this JSON through the v2 checkpoint header. The kernel reads and writes the tables through `LedgerState`'s tables over one backing (`LedgerTablesBackend`: `empty`, `get`, `mutate`, `range`), and execution forks before writing. `genesisState` validates the genesis before the binder signs the `bind`; the initial state names the empty tree (`EMPTY_TABLES_ROOT`) and carries the genesis entries in `pending`, so a replica's CAS needs no genesis nodes. The first accepted transition commits them.

### 2.2 The tables tree

All twelve tables live in one order-keyed prolly tree, domain `chronolog-ledger/tables/v1` (`TABLES_DOMAIN`), Chronolog's default chunker (`targetSize 32, minSize 4, maxSize 256`). An entry's key is `<table>/<lowercase hex of the key bytes>` and its value the lowercase hex of the table value's canonical Strict Ledger CBOR (`tableKey`, `state.ts`):

| Table | Key bytes | Value (Strict Ledger CBOR) |
|---|---|---|
| `objects` | `objectId` (32 bytes) | `VersionedObject` (`encodeVersionedObject`) |
| `accounts` | `principalId` ‖ `resourceId` (64 bytes, `accountKey`) | `AccountRecord` `{ balance }` as `bstr(32)`; no entry when the balance is 0 |
| `consumed` | `encodeLedgerCbor([objectId, version])` (`consumedKey`, `rules.ts`) | `ConsumedMarker` `{ txId, factId, authorTimeMs, object }`; the consuming fact's position in authored order is `(authorTimeMs, factId)` |
| `definitions` | `resourceId` | `ResourceDescriptor`, `maxSupply` as `bstr(32)` or null |
| `supply` | `resourceId` | `SupplyRecord` `{ resourceId, totalMinted, totalBurned, circulating }`, each amount `bstr(32)` |
| `units` | `resourceId` ‖ unit (64 bytes) | `{ mintTxId }` |
| `grants` | the capability's `objectId` | `GrantRecord` (`encodeGrantRecord`) |
| `programs` | the program digest (`programRef`) | the program's canonical bytes, as `bstr` |
| `intentions` | the Chronolog effect id | `{ id, topic, payload }`; the payload holds only text, lists and maps of text |
| `imports` | `actor \|\| importId` | `{ txId, atMs, sourceLogId, sourceDomainId }`; `atMs` is the using fact's authorTime |
| `requests` | `requestKey(body)` | `{ txId, outcomeDigest }` |
| `receipts` | `planId` | `{ txId, outcomeDigest }` |

Every accepted transition writes a receipt, and one with a `commandId` a request too; `outcomeDigest = SHA-256(encodeLedgerCbor(['accepted', txId]))`. No receipt is ever removed; Spec 03 §1.3 says what removing one would need. Lean's `tableEntries` models every table. A read of the empty tree (`EMPTY_TABLES_ROOT`) touches no CAS node, so a replica can query a freshly bound genesis read-only; the empty tree is created when the first writes commit (`TablesView`, `state.ts`).

**Two backings, one root.** In the QuickJS reducer the backing is the `chronolog:prolly` builtin, which takes and returns strings and stores `utf8(key) → utf8(value)`. In Node (kernel, witness, tests) it is `prollyTablesBackend` (`node-tables.ts`) over a CAS, calling the package's `createEmptyProllyTreeSync`, `getProllyEntrySync`, `mutateProllyTreeSync` and `rangeProllyEntriesSync`; a node the CAS lacks throws `MissingTableNode`. `conformance/prolly-parity.test.ts` checks that both give the same roots, for synthetic entries and root for root along an escrow. Chronolog charges fuel per CAS node a call reads or writes, against the ledger domain's 5,000,000 per fact; the same test pins what an escrow costs. A ledger that vaults elsewhere check (Spec 07) computes its trees inside the reducer instead, with the package's code over the nodes the host hands out (`tablesOver`, `witness-tables.ts`), as whoever runs a step of it again does over a witness: so both read, and count, the same nodes.

### 2.3 The ledger state commitment and how a row is opened

**Tables root.** The ledger state commitment is the root of the tables tree: the 32 bytes of its root header's CAS hash (§2.4), the hex in `LedgerStateJson.tables` (`ledgerStateRoot`). An empty tree has a root header too, so the commitment is never null. It is the `domainStateRoot` that a committee signs ([Spec 06 §2](06-COMPOSITION-AND-MINIMAL-CORE.md)), and the state before and after each step of a claim ([Spec 07](07-DISPUTES.md)).

**Opening a row.** Whoever holds the root can check one entry, or that there is none, with a Chronolog proof (`verifyProllyProof` with the expected key, `order-keyed` mode and the domain `chronolog-ledger/tables/v1`). `checkImport` does it for a row of another ledger, and refuses with `import:not_in_state` ([Spec 06 §1.4](06-COMPOSITION-AND-MINIMAL-CORE.md)). For reads of several rows the tree nodes themselves are evidence (§3.1).

### 2.4 The tree encoding

As implemented by Chronolog's `packages/prolly/src/chunker.ts` and Lean's `Prolly.lean`. Hex is lowercase; `be32` is 4-byte big-endian; CBOR is canonical (map keys sorted by their encoded bytes, so shorter keys first).

**Entries.**

| Item | Definition |
|---|---|
| storage key | `utf8(key string)`; order-keyed, so the key is not hashed |
| order | bytewise by storage key; on a duplicate key in one mutation the last write wins |
| value bytes | `utf8(value string)` |
| `valueHash` | `casHash(valueBytes, links)`, links = every `cas:sha256-<64 hex>` substring of the value (`prollyValueLinks`); hex text has none, so `[]` |

**Hashes.**

| Name | Definition |
|---|---|
| `casHash(bytes, links)` | `SHA-256(be32(16) ‖ "chronolog/cas/v1" ‖ 0x00 ‖ CBOR [bstr bytes, [bstr(32) link…]])`, links made unique and sorted by hex. With no links the CBOR is `0x82`, the bstr head and bytes, then `0x80`. |
| `entryHash` | `SHA-256("chronolog-prolly-entry/v1:" ‖ CBOR [bstr storageKey, bstr(32) valueHash])` |
| `inner(lc, lh, rc, rh)` | `SHA-256("chronolog-prolly-inner/v1:" ‖ CBOR [uint lc, bstr(32) lh, uint rc, bstr(32) rh])` |
| `nodeMerkle(level, count, root)` | `SHA-256("chronolog-prolly-node/v1:" ‖ CBOR [uint level, uint count, bstr(32) root])` |
| empty `merkleRoot` | `SHA-256("chronolog-prolly-empty/v1")` = `07e3838c3b1896c92021dfe26e0394095ae5ea477e85a4e8fbd7149e21d91dfc` |
| `isBoundary(key, level)` | `be32(SHA-256("chronolog-prolly-boundary/v1:" ‖ be32(level) ‖ key)[0..4]) < floor(2^32 / 32) = 134217728` |

**Binary Merkle** (RFC 6962 shape) over items `(count, hash)`: one item is its own root; otherwise split at `k`, the largest power of two below `n`, and combine to `(lc + rc, inner(lc, lh, rc, rh))`. Leaf items are `(1, entryHash)`, branch items `(child.count, child.merkleHash)`. A node's `merkleHash = nodeMerkle(level, total count, binary root)`.

**Chunking** `chunk(items, keyOf, level)`: append each item to the current chunk; close it at 256 items, or at 4 or more when `isBoundary(keyOf(item), level)`; a non-empty tail is the last chunk.

**Levels.**

1. Leaves = `chunk(sorted entries, storageKey, 0)`. Each leaf becomes a child `{ maxKey, casHash, merkleHash, count }`: `maxKey` its last storage key, `casHash = casHash(leafBytes, its entries' valueHashes)`.
2. Set `height = 0`. While more than one child remains: `height += 1`; `chunk(children, maxKey, height)`; each group becomes a branch at `level = height`, linking its children's `casHash`es, with the last child's `maxKey`.
3. The remaining child is the top. Incremental mutation re-chunks only the touched span and gives the same root (`prolly-parity.test.ts` checks `prollyTreeRoot` against `mutateProllyTreeSync`).

**Node CBOR** (`format` = `"chronolog-prolly-node/v1"`):

| Node | Map | CAS links |
|---|---|---|
| leaf | `{ format, kind: "leaf", level: 0, entries: [[bstr storageKey, bstr(32) valueHash]…], merkleHash: bstr(32) }` | the entries' `valueHash`es |
| branch | `{ format, kind: "branch", level: uint ≥ 1, children: [[bstr maxKey, bstr(32) casHash, bstr(32) merkleHash, uint count]…], merkleHash }` | the children's `casHash`es |
| root header | `{ format, kind: "root", keyMode: "order-keyed", domain: "chronolog-ledger/tables/v1", chunker: [32, 4, 256], count: uint, height: uint, merkleRoot: bstr(32), node: bstr(32) top casHash }`; when `count = 0`: `height 0`, the empty `merkleRoot`, and `node` a zero-length bstr | `[top casHash]`, or `[]` when empty |

`tablesRoot = casHash(rootHeaderBytes, links)`. Its 32 bytes are the ledger state commitment (§2.3).

**Vectors.** `h(s)` = hex SHA-256 of `utf8(s)`. Entry `i` of an `n`-entry tree has key `"objects/" + h("key" + i)` and value `h("value" + i)`.

| Tree | `tablesRoot` | Height | Also |
|---|---|---|---|
| empty | `c8d2a2faffac41f71f26c294b42fd997ce116a1c15dc9bcbf768baf30e05b840` (`EMPTY_TABLES_ROOT`) | 0 | root header bytes below |
| n = 3 | `d31ad2bebd47e9999a1490ef1a0df8317a985ba7be75b6d94743dfaff4fbafa2` | 0 | `merkleRoot` `d63d7bef631c5714917c6b38894d707efecfa8eb2b5e5b0396e44499c5feaca5`; leaf `casHash` `7fc45270d4d67d57fe8ee48e034c67b27bb90de519ac880084209b833b2b2428` |
| n = 40 | `e21c559f9f5bb1bc93dd911f715d3d7d90ffd643144394f7ced43699221e4f9f` | 0 | no boundary |
| n = 58 | `4ae5f1509645512d828a2de1ab699625ef639c89669abaaf2e3681f9e54fc484` | 1 | first two-level tree, boundary at sorted index 18; `merkleRoot` `b1d2fef9bf01a03b6aafa4bea3b8231535e24f54ff3caf55bc55945f7b6e55a6`; top branch `casHash` `9a426deef42e1fdfb20fd6355490fa9afdbd08f36beb0a070d4dcdd550943424` |
| n = 300 | `59e7f1ad1f1e5b40f39e9bc07c9ea510e47dc1c77c628b5a2f3b3bed60e4ddaa` | 1 | |
| n = 1000 | `e37422fe4f8e85e7de2e8bf95954138c93dcda0b0b08be951bea2b792bc48115` | 2 | |
| maxsize | `31cb090a81dc9deb8507dc728c2d8cf754c3111757cd5a3f06acf0fbd177a4ee` | 1 | the first 300 keys `"objects/" + h("key" + i)` (i = 0, 1, …) with `isBoundary(key, 0)` false, the j-th kept key valued `h("value" + j)`; the leaf splits at 256 |

Empty root header bytes:

```text
a9646b696e6464726f6f74646e6f64654065636f756e740066646f6d61696e781a6368726f6e6f6c6f672d6c65646765722f7461626c65732f763166666f726d617478186368726f6e6f6c6f672d70726f6c6c792d6e6f64652f76316668656967687400676368756e6b657283182004190100676b65794d6f64656b6f726465722d6b657965646a6d65726b6c65526f6f74582007e3838c3b1896c92021dfe26e0394095ae5ea477e85a4e8fbd7149e21d91dfc
```

Lean's `#guard`s check the empty, n = 3, n = 40 and n = 58 roots (and n = 58's height) at build; `conformance/prolly-parity.test.ts` computes all seven with Chronolog's prolly and runs `crl-oracle prolly-check` (one JSON line per vector: `vector`, `root`, `height`, `matches`), and pins every root and height (`maxsize` height 1). The golden vectors compare tables roots between the TS kernel and the Lean oracle (`conformance/golden-vectors.test.ts`, GV-07 to GV-12).

---

## 3. Stateless Transition Witnesses

### 3.1 The witness

A witness is the CAS nodes that some reads of the tables touch, each with its bytes and the hashes it links (`WitnessNode`). `recordReads(state, read)` runs `read` and writes down every node it needs; `witnessTables(nodes)` gives tables back over those nodes alone. Both need nothing but the root, so the same way serves a reader who wants to see a few rows (`examples/committee-demo`) and home, which runs a whole step again.

- **Each node is stored under the hash of its own content.** A changed or foreign node lands under another hash, and the walk does not find it.
- **A missing node is never an absent entry.** The read throws `MissingTableNode`; nothing was learned.
- **Programs are entries of the table `programs`,** so they need no field of their own.
- **The reader brings the root and the ledger's identity** (`logId`, `domainId`), which the tree does not commit.

### 3.2 Running a step again

`runStep` and `runByRules` (`packages/ledger-program/src/judge.ts`) run the kernel's own `executeTransition` over such tables, from the root before the step. That is what home does with a step it is shown; what a step commits to, its bounds and what each outcome means is [Spec 07 §3 and §7](07-DISPUTES.md). A refusal of the kernel is a refusal. Anything missing, malformed or too large shows nothing.

*Until 2026-12-23 `verifyStep` and `LedgerWitness` did the same a second time, with a format of their own that no ledger used.*

### 3.3 On the state tree

The ledger's state moves to Chronolog's state tree (Chronolog's `docs/STATE_TREE.md`, §8 is the format). The top is a map with the twelve tables of §2.2 by their names, each always there; a table is a map of byte strings from a row's key to its bytes, and a program's row is its canonical bytes. `domainStateRoot` is the digest of the top. Lean has this layout (`LedgerState.tables`, `StateTreeRows.lean`) and its proofs; until the Rust rules run, the reducer and the judge work as in §2.2 and §3.2.

**What a reader's answer is worth.** An edit through a witness gives a root, is `refused`, or finds something `missing`.

* `refused` is a verdict about the edit: the whole state refuses it too.
* `missing` is none, neither for the edit nor against it. It only says that the witness is too small. In a dispute it counts against whoever had to bring the witness, never against the transition.
* A witness can be too small and wrong at once. Which of the two a reader then reports is open, so nobody may decide anything by that difference. Neither is ever "accepted" or "not there".

**What a judge asks of an edit of a private state,** with the keys its signer handed over for it:

1. Are the keys the ones the signer committed to (`keysHash`)?
2. Do they cover the edit (`covered`)? If not, that is the signer's own fault: `covered` is a call they can make before they sign.
3. Does the edit give the claimed root? A refusal here is the refusal of the public edit, whoever made the keys (`private_verdict`), so the signer cannot blame them. For a wrong root the signer answers either way, since they committed to both.

### 3.4 Size, disclosure and Phase 3 targets

A witness grows with the tree's depth and the chunks a transition touches, not with the table sizes. It discloses what its nodes hold: the plaintext keys (`<table>/<hex key>`, order-keyed) and value hashes of every entry in a leaf chunk it carries, the tree's shape and cardinality, and the values the transition reads. A `chronolog-prolly-proof/v1` inclusion proof is a blinded Merkle path that discloses no neighbouring key or value; an absence proof discloses its bracketing neighbours' keys and value hashes. Hiding keys, cardinality or equality across proofs needs encrypted domains or zero-knowledge proofs ([Spec 06 §4](06-COMPOSITION-AND-MINIMAL-CORE.md)).

A Pass-2 review probe against upstream `@chronolog/prolly` (`targetSize 16, minSize 4, maxSize 64`, hash-keyed; 100,000 objects, 100,000 consumed markers, 10,000 author heads; 100 trials of a 2-in/2-out transfer) measured a 1,222 B median inclusion proof, a 1,760 B median absence proof, and 82.3 KiB median / 101.2 KiB p95 of mutation spines alone. No test in this repository reproduces these numbers, and the ledger tree uses the default chunker and order-keyed mode. The Phase 3 target (design) is a complete 2-in/2-out witness of at most 48 KiB median and 64 KiB p95 at that scale.

---

## 4. Checkpoints and Missing Content

The ledger has no checkpoint format. A Chronolog checkpoint of the ledger domain carries the topic's JSON (§2.1), whose `tables` root names the tree; the tree's nodes are CAS content a replica fetches as it reads them ([Spec 02 §5.1](02-TEMPORAL-SEMANTICS.md)).

A tree node, program bundle or interpreter missing from a replica's CAS interrupts Chronolog's fold with `FoldInterruptedError` `missing-content`, and nothing is committed for the fact ([Spec 02 §5.2](02-TEMPORAL-SEMANTICS.md)). In a witness a missing node is never an absence (§3.1), so a verifier missing data can never accept a spent `(objectId, version)` as unspent.

---

## 5. Properties and Acceptance Gates

### 5.1 Properties

| # | Property | Statement | Test | Phase ([Spec 06 §4](06-COMPOSITION-AND-MINIMAL-CORE.md)) |
| :--- | :--- | :--- | :--- | :---: |
| **P1** | **Tree history independence** | The tables root depends only on the logical key-value map, never on insertion order or batching, and the Node and QuickJS backings give the same root. | `conformance/prolly-parity.test.ts` (builtin vs Node, batch build vs mutation); Lean `Prolly.lean` vectors (§2.4); the golden vectors' tables roots | Phase 0–1 |
| **P2** | **Domain isolation** | A fact in one domain leaves another domain's ledger state unchanged. | partial: Spec 02 `TS-05`; Lean `transition_stays_home` | Phase 1–2 |
| **P3** | **Opening soundness** | `verifyProllyProof` accepts an inclusion proof iff the key is in the tree with exactly that value and an absence proof iff it is not, for the expected key mode and domain. A witness missing a node the step needs shows nothing. | Lean `proof_sound`; `conformance/prolly-parity.test.ts`; `conformance/judge-parity.test.ts` | Phase 1 |
| **P4** | **A step over its witness is the step** | From the root before it, over the nodes it reads, a step gives the same outcome, code, root after it, effects and fuel as on the full state. | `conformance/judge-parity.test.ts`; no randomized differential suite | Phase 3 |
| **P6** | **Plaintext non-disclosure** | No key or value plaintext outside the chunks a transition touches appears in its witness, and no neighbouring key or value appears in an inclusion proof. | none | Phase 3 |

ID P5 is not used: Chronolog's fold owns fault resumption ([Spec 02 §5.2](02-TEMPORAL-SEMANTICS.md)).

Mutation targets and the assertion meant to catch each (this repository has no mutation runner, so none is confirmed): a value byte changed in `node-tables.ts` only (the builtin-vs-Node root comparison in `prolly-parity.test.ts`); a witness missing one node (the forgeries in `conformance/judge-parity.test.ts`); a consumed marker without `authorTimeMs` (the GV-07 tables root against Lean's).

### 5.2 Gates

Gates must give bit-identical roots and proof hashes on Node.js, Chromium and Cloudflare Workers (`workerd`).

| Gate | Phase | Workload | Criterion | Test |
| :--- | :---: | :--- | :--- | :--- |
| **G2 — Large-state read proofs** | Phase 3 | 100,000 objects and 100,000 consumed markers | Median inclusion proof ≤ 1.5 KiB, median absence proof ≤ 2.0 KiB, verify < 1.0 ms. | none |
| **G3 — Witness budget** | Phase 3 | 2-in/2-out transfer at 100,000 objects, plus adversarial chunk-boundary runs | Complete witness ≤ 48 KiB median / ≤ 64 KiB p95; the step again ≤ 10 ms. The largest step a judge takes is [Spec 07 §7.2](07-DISPUTES.md). | partial: `conformance/dispute-cost.test.ts` |
| **G5 — Differential equivalence** | Phase 3 | ≥ 10,000 randomized transition sequences (splits, merges, fresh outputs, successors, revocations, double spends) | 0 divergences between a step on the full state and over its witness; 0 byte differences across runtimes. | none |
| **G6 — A witness too small shows nothing** | Phase 3 | Drop any node, change a node's bytes, change the root | Nothing shown in 100% of cases; 0 false acceptances. | `conformance/judge-parity.test.ts` (findings with anything in them changed) |

IDs G1 and G4 are not used: author heads are Chronolog's register, and checkpoint cold boot is Spec 02 `TS-07`.
