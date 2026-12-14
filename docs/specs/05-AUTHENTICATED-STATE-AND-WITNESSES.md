# 05 — Authenticated State & Stateless Witnesses

**Status:** Active foundational specification (Pass 4, 2026-12-14).
**Central question:** *What must a verifier possess to validate a ledger transition without the full ledger state?*
**Upstream dependencies:** Chronolog's `chronolog:prolly` builtin and the prolly code of `@chronolog/peer-session` at `a20f857a` (`vendor/chronolog/chronolog-peer-session-a20f857a.tgz`: chunker, tree, `chronolog-prolly-proof/v1` proofs, `verifyProllyProof`). Node imports it from the tarball, so both backings run the same code.
**Companion specs:** [00](00-CHRONOLOG-REFACTORS.md) · [01](01-COMPUTATION-AND-EVIDENCE.md) · [02](02-TEMPORAL-SEMANTICS.md) · [03](03-RESOURCES-AND-AUTHORITY.md) · [04](04-EXECUTABLE-TRANSITION-SEMANTICS.md) · [06](06-COMPOSITION-AND-MINIMAL-CORE.md)

> **Ownership ([Spec 00 §2.1](00-CHRONOLOG-REFACTORS.md)):**
> * **This specification owns:** the ledger topic's storage (`LedgerStateJson`, `packages/ledger-program/src/state.ts`), the ledger tables tree (its keys, values, domain, chunker and encoding), the ledger state commitment (the tables root), the export opening, `TransitionWitness` and `verifyStep` (`packages/runtime/src/witness.ts`).
> * **Imported:** `principalId`, the hash preimage registry and Strict Ledger CBOR from [Spec 00 §2](00-CHRONOLOG-REFACTORS.md). `ExecutionFrontier`, `FinalCutInput` and the `inputFrontierHash` preimage from [Spec 02 §2.2–§2.3](02-TEMPORAL-SEMANTICS.md); checkpoints are Chronolog's ([Spec 02 §5.1](02-TEMPORAL-SEMANTICS.md)). `U256` (`bstr(32)` unsigned big-endian), `OwnershipGuard`, `VersionedObject`, `ResourceDescriptor`, `SupplyRecord`, `ConsumedMarker`, `IntentBody`, `TransitionIntent` and the kernel's stages from [Spec 03](03-RESOURCES-AND-AUTHORITY.md). `BatchContext` and `executeTransition` from the kernel (`packages/ledger-program/src/kernel.ts`). The golden vectors (11) from [Spec 06 §5](06-COMPOSITION-AND-MINIMAL-CORE.md).
>
> **Non-frozen notice:** wire tags and domain separators here are working identifiers until the independent Lean 4 and TypeScript evaluators pass all 11 golden conformance vectors ([Spec 06 §5](06-COMPOSITION-AND-MINIMAL-CORE.md)).

---

## 1. Scope

On a page log, Chronolog owns order, heads, finality and the log's state root. The ledger owns one topic's content: a small JSON state that names the root of one Chronolog prolly tree holding all seven ledger tables (§2). That root is the ledger state commitment. There is one commitment chain, checkpoint `stateRoot` → topic state → tables root → entry. A transition witness is the CAS nodes the transition reads plus the predicate programs it runs, so a verifier holding only the pre-state root can re-run the kernel and recompute the post-state root (§3).

---

## 2. Ledger State and the Tables Tree

### 2.1 Storage: `LedgerStateJson`

The ledger topic's state is small JSON (the page-log fold carries no bigint or bytes):

```ts
export interface LedgerStateJson {
  readonly format: 'chronolog-ledger-state/v2'
  /** The tables root (§2.3), 'cas:sha256-<64 lowercase hex>'. */
  readonly tables: string
  /** Entries not yet in the tree (key -> value hex): a binding's initial state carries its genesis here. */
  readonly pending?: Readonly<Record<string, string>>
  /** Effect intentions by Chronolog effect id (`ctx.effectId`), as `chronolog/effects` reads them. */
  readonly intentions: Readonly<Record<string, EffectIntention>>
}
export interface EffectIntention { readonly id: string; readonly topic: string; readonly payload: JsonValue }
```

There is no height: a transition's position is its fact's `(authorTime, factId)`. Effect intentions stay in the JSON, where the closed `chronolog/effects` program reads its source half; the same fact's release checks them. Chronolog's checkpoint `stateRoot` commits this JSON through the v2 checkpoint header. The kernel reads and writes the tables through `LedgerState`'s tables over one backing (`LedgerTablesBackend`: `empty`, `get`, `mutate`, `range`), and execution forks before writing. `genesisState` validates genesis objects and resource definitions before the binder signs the `bind`; the initial state names the empty tree (`EMPTY_TABLES_ROOT`) and carries the genesis entries in `pending`, so a replica's CAS needs no genesis nodes. The first accepted transition commits them.

### 2.2 The tables tree

All seven tables live in one order-keyed prolly tree, domain `chronolog-ledger/tables/v1` (`TABLES_DOMAIN`), Chronolog's default chunker (`targetSize 32, minSize 4, maxSize 256`). An entry's key is `<table>/<lowercase hex of the key bytes>` and its value the lowercase hex of the table value's canonical Strict Ledger CBOR (`tableKey`, `state.ts`):

| Table | Key bytes | Value (Strict Ledger CBOR) |
|---|---|---|
| `objects` | `objectId` (32 bytes) | `VersionedObject` (`encodeVersionedObject`) |
| `consumed` | `encodeLedgerCbor([objectId, version])` (`consumedKey`, `kernel.ts`) | `ConsumedMarker` `{ txId, factId, authorTimeMs }`; the consuming fact's position in authored order is `(authorTimeMs, factId)` |
| `definitions` | `resourceId` | `ResourceDescriptor`, `maxSupply` as `bstr(32)` or null |
| `supply` | `resourceId` | `SupplyRecord` `{ resourceId, totalMinted, totalBurned, circulating }`, each amount `bstr(32)` |
| `consumed-exports` | `exportId` | `{ consumedTxId, consumedAtMs, sourceLogId, sourceDomainId }`; `consumedAtMs` is the consuming fact's authorTime |
| `requests` | `requestKey(body)` | `{ txId, outcomeDigest }` |
| `receipts` | `txId` | `{ txId, outcomeDigest }` |

`requests` and `receipts` are written only for an intent with a `commandId`; `outcomeDigest = SHA-256(encodeLedgerCbor(['accepted', txId]))`. Effect intentions are in no table (§2.1). Lean's `tableEntries` (`Resources.lean`) models every table except `consumed-exports`: no Lean transition redeems a certified export, so that table would always be empty. A read of the empty tree (`EMPTY_TABLES_ROOT`) touches no CAS node, so a replica can query a freshly bound genesis read-only; the empty tree is created when the first writes commit (`TablesView`, `state.ts`).

**Two backings, one root.** In the QuickJS reducer the backing is the `chronolog:prolly` builtin, which takes and returns strings and stores `utf8(key) → utf8(value)`. In Node (kernel, witness, tests) it is `prollyTablesBackend` (`node-tables.ts`) over a CAS, calling the tarball's `createEmptyProllyTreeSync`, `getProllyEntrySync`, `mutateProllyTreeSync` and `rangeProllyEntriesSync`; a node the CAS lacks throws `MissingTableNode`. `conformance/prolly-parity.test.ts` checks that both give the same roots, for synthetic entries and root for root after genesis, GV-09 funding and GV-10 release. Chronolog charges fuel per CAS node a call reads or writes: an escrow funding costs 50 fuel (9 calls) and its release 44 (8 calls), against the page-log fold's 1,000,000 per fact (same test).

### 2.3 The ledger state commitment and the export opening

**Tables root.** The ledger state commitment is the root of the tables tree: the 32 bytes of its root header's CAS hash (§2.4), the hex in `LedgerStateJson.tables` (`ledgerStateRoot`). An empty tree has a root header too, so the commitment is never null. The tables root is `domainStateRoot` everywhere: in `ExecutionFrontier` ([Spec 02 §2.3](02-TEMPORAL-SEMANTICS.md)), as a witness's pre- and post-state (§3), in `LedgerStepStatement.preStateDigest` and `postStateDigest` (`packages/runtime/src/proof-backend.ts`), in certified exports, and in the bft-qc `ExecutionSignable.domainStateRoot` ([Spec 06 §2](06-COMPOSITION-AND-MINIMAL-CORE.md)).

**Export opening** (`proofRecord` in `verifyCertifiedExport`, `packages/core/src/evidence.ts`; evidence only). `ExportCommitmentOpening` is `{ stateProof, checkpointHeader? }`:

1. `stateProof` must be an inclusion proof (else `export:wrong_proof_kind`). The verifier calls `verifyProllyProof(root, stateProof, { expectedKey: utf8('objects/' + hex(core.stateKey)), expectedKeyMode: 'order-keyed', expectedDomain: 'chronolog-ledger/tables/v1' })` from `@chronolog/peer-session`, with `root = ExecutionFrontier.domainStateRoot` (else `export:bad_prolly_proof`).
2. It decodes the proven value (hex text of CBOR) as a `VersionedObject` and requires `objectId = core.stateKey`, `domainId = core.sourceDomainId` and the datum's `exportId` equal to the export's (else `export:core_binding_mismatch`).
3. `checkpointHeader`, when present, is the JSON of a Chronolog checkpoint header. `checkpointNamesTables` requires its `state.topics` to hold `core.sourceTopic` with state `{ tables: 'cas:sha256-<root>' }` (else `export:bad_opening_chain`). It does not check the header against a checkpoint `stateRoot`.

`sourceTable` is always `'objects'`; payouts are effect intentions released through `chronolog/effects`. No verifier opens an `object-version` subject yet. Lean's `verifyOpening` (`SettlementQc.lean`) recomputes the root from the whole entry list instead of a proof, looks the record up under `objects/<core.stateKey>` (absent: `export:bad_prolly_proof`) and checks `objectId`, `domainId` and the datum's `exportId` with the same codes. GV-18's `openings` cases (honest, wrong domain, wrong object, no `exportId`, absent) agree with TS except the absent key, which TS refuses as `export:wrong_proof_kind` because its proof is an absence proof.

### 2.4 The tree encoding

As implemented by the tarball's `packages/prolly/src/chunker.ts` and Lean's `Prolly.lean`. Hex is lowercase; `be32` is 4-byte big-endian; CBOR is canonical (map keys sorted by their encoded bytes, so shorter keys first).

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

Lean's `#guard`s check the empty, n = 3, n = 40 and n = 58 roots (and n = 58's height) at build; `conformance/prolly-parity.test.ts` computes all seven with the tarball's prolly and runs `crl-oracle prolly-check` (one JSON line per vector: `vector`, `root`, `height`, `matches`), and pins every root and height (`maxsize` height 1). The golden vectors compare tables roots between the TS kernel and the Lean oracle (`conformance/golden-vectors.test.ts`, GV-07 to GV-12). The GV-07 post-state root is `dc6c24b48f898c7b01745fa5a9caa81db06591511e26eb9c16cd7c1d6b47ddee` (GV-08 leaves it unchanged); `prolly-parity.test.ts` pins GV-09 `79fbba16e5ca0d369f33d747d5c74a7ececdf86881fa9d2f43aa98ac23e09b40` and GV-10 `c870ca51918c4e8d72c5219b57645a3d3b394f405e974b0a744eae1eb44cb69d`.

The `inputFrontierHash` of a final cut, which names no tables root, is defined in [Spec 02 §2.2](02-TEMPORAL-SEMANTICS.md).

---

## 3. Stateless Transition Witnesses

### 3.1 The witness, pre-state and context

```ts
export interface WitnessNode { bytes: Uint8Array; links: Uint8Array[] }   // a CAS node and the 32-byte hashes it links
export interface TransitionWitness {
  format: 'chronolog-ledger-witness/v3'
  root: Bytes32                // the pre-state tables root
  nodes: WitnessNode[]         // every CAS node the transition reads, sorted by hash
  programs: Uint8Array[]       // encoded programs of the required predicates, by sorted digest
}
export interface LedgerPreState { readonly logId: Bytes32; readonly domainId: string; readonly stateDigest: Bytes32 }
```

`generateTransitionWitness(state, intent, ctx)` runs the transition over a CAS view that records every node read: the tree nodes and value blobs the kernel's reads visit and the nodes the commit of the post-state walks. The witness is encoded as the Strict Ledger CBOR of that object (`encodeTransitionWitness`); `decodeTransitionWitness` refuses another format or non-canonical bytes.

The verifier trusts its `LedgerPreState`: the ledger's identity (`logId`, `domainId`, which the tree does not commit) and the pre-state tables root. The context is the kernel's `BatchContext` ([Spec 02 §2.0](02-TEMPORAL-SEMANTICS.md)): `effectiveTimeMs`, `factId`, `authority` (`authorityCutMs`, keys, revocations, caps), `remainingStatementFuel`, agreements, exports, the signature verifier and optionally the wasm interpreter; `verifyStep` replaces `programs` with the witness's. The caller supplies it as every replica derives it from the Chronolog fact. Heads, order, finality and authority-domain state are not part of a witness, and no ambient store, network or clock is read.

### 3.2 `verifyStep`

`verifyStep(pre, witness, intent, ctx)` runs the same `executeTransition` the reducer runs, from the trusted pre-root, over a memory CAS that holds only the witness's nodes:

1. **Size.** The encoded witness must fit `ctx.maxWitnessBytes` (default `MAX_CBOR_BYTES`, 16 MiB) and the CBOR byte cap, else `WITNESS_BUDGET_EXCEEDED`.
2. **Pre-state.** `format` must be v3 and `root` must equal `pre.stateDigest`, else `ERR_PRESTATE_HEADER_MISMATCH`.
3. **Seed.** Each node enters a fresh memory CAS under `casHash(bytes, links)`. A changed or foreign node lands under another hash, so the walk does not find it.
4. **Programs.** The required predicates are derived from the state read through the tree. The witness must carry exactly that many programs (else `WITNESS_INCOMPLETE`), each decoding to the program whose digest is next in sorted order (else `CAS_HASH_MISMATCH`).
5. **Execution.** `executeTransition` reads and writes the tables from the pre-root through `prollyTablesBackend` (§2.2). A node the walk needs and the CAS lacks throws `MissingTableNode`: `WITNESS_INCOMPLETE`, never an absent entry and never a host fault. A kernel rejection returns `{ ok: false, code, stage }`. No step checks a decoded object's `objectId` or `domainId`: the root commits each key to its value, and the kernel refuses an intent whose `logId` or `domainId` differs from the pre-state's as `intent:wrong_domain` at stage 1.
6. **Result.** On acceptance: `{ ok: true, postStateDigest, txId, effects, programRefs, fuelUsed, witnessBytes }`, the effects in the clear as the kernel decided them. The caller compares `postStateDigest` with the root it expects (the next `LedgerStepStatement`, the claimed `ExecutionFrontier.domainStateRoot`).

Any `Rejection` thrown during verification returns `{ ok: false, code, stage: 0 }`; `MissingTableNode`, `TypeError` and `RangeError` return `WITNESS_INCOMPLETE` at stage 0. The reference step proof backend (`createReferenceStepProofBackend`, `proof-backend.ts`, test only) re-executes an `escrow_v1` Release through `verifyStep` with the pinned interpreter and states the result as a `LedgerStepStatement` (`preStateDigest`, `postStateDigest`, `statementFuelUsed`, `programRefs`, `effectRequestKey`, `effectsDigest`, `cut`). The statement binds each payout to the Chronolog effect id it is released under: the verifier reads the fact's request (log, partition, author, `commandId`) from the fact itself, and a statement whose `effectRequestKey` or effect ids differ from that request's is refused (`CORROBORATION_BINDING_MISMATCH`); its binding is in [Spec 02 §2.1](02-TEMPORAL-SEMANTICS.md) ([Spec 01](01-COMPUTATION-AND-EVIDENCE.md), [Spec 06 §2.4](06-COMPOSITION-AND-MINIMAL-CORE.md)).

### 3.3 Size, disclosure and Phase 3 targets

A witness grows with the tree's depth and the chunks a transition touches, not with the table sizes. It discloses what its nodes hold: the plaintext keys (`<table>/<hex key>`, order-keyed) and value hashes of every entry in a leaf chunk it carries, the tree's shape and cardinality, and the values the transition reads. A `chronolog-prolly-proof/v1` inclusion proof is a blinded Merkle path that discloses no neighbouring key or value; an absence proof discloses its bracketing neighbours' keys and value hashes. Hiding keys, cardinality or equality across proofs needs encrypted domains or zero-knowledge proofs ([Spec 06 §4](06-COMPOSITION-AND-MINIMAL-CORE.md)).

A Pass-2 review probe against upstream `@chronolog/prolly` (`targetSize 16, minSize 4, maxSize 64`, hash-keyed; 100,000 objects, 100,000 consumed markers, 10,000 author heads; 100 trials of a 2-in/2-out transfer) measured a 1,222 B median inclusion proof, a 1,760 B median absence proof, and 82.3 KiB median / 101.2 KiB p95 of mutation spines alone. No test in this repository reproduces these numbers, and the ledger tree uses the default chunker and order-keyed mode. The Phase 3 target (design) is a complete 2-in/2-out witness of at most 48 KiB median and 64 KiB p95 at that scale.

---

## 4. Checkpoints and Missing Content

The ledger has no checkpoint format. A Chronolog checkpoint of the ledger domain carries the topic's JSON (§2.1), whose `tables` root names the tree; the tree's nodes are CAS content a replica fetches as it reads them ([Spec 02 §5.1](02-TEMPORAL-SEMANTICS.md)).

A tree node, program bundle or interpreter missing from a replica's CAS interrupts Chronolog's fold with `FoldInterruptedError` `missing-content`, and nothing is committed for the fact ([Spec 02 §5.2](02-TEMPORAL-SEMANTICS.md)). In stateless verification a missing node is `WITNESS_INCOMPLETE` and never an absence (§3.2), so a verifier missing data can never accept a spent `(objectId, version)` as unspent.

---

## 5. Properties and Acceptance Gates

### 5.1 Properties

| # | Property | Statement | Test | Phase ([Spec 06 §4](06-COMPOSITION-AND-MINIMAL-CORE.md)) |
| :--- | :--- | :--- | :--- | :---: |
| **P1** | **Tree history independence** | The tables root depends only on the logical key-value map, never on insertion order or batching, and the Node and QuickJS backings give the same root. | `conformance/prolly-parity.test.ts` (builtin vs Node, batch build vs mutation); Lean `Prolly.lean` vectors (§2.4); GV-07 to GV-12 tables roots | Phase 0–1 |
| **P2** | **Domain isolation** | A fact in one domain leaves another domain's ledger state unchanged. | partial: Spec 02 `TS-05`; Lean `transition_preserves_other_domains` | Phase 1–2 |
| **P3** | **Opening soundness** | `verifyProllyProof` accepts an inclusion proof iff the key is in the tree with exactly that value and an absence proof iff it is not, for the expected key mode and domain. A witness missing a node the transition needs fails closed. | `conformance/witness.test.ts` (forged, missing, misbound and oversized witnesses fail closed); `conformance/golden-vectors.test.ts` (`export:bad_opening_chain`, `export:bad_prolly_proof`); no test reaches `export:core_binding_mismatch` or `export:wrong_proof_kind` | Phase 1 |
| **P4** | **Stateless-vs-full equivalence** | For a full pre-state with tables root `R`, `verifyStep` from `R` over `generateTransitionWitness(...)` returns the same outcome, rejection code and stage, post-state root, effects and fuel as `executeTransition` on the full state. | partial: `conformance/witness.test.ts` (GV-07/GV-08 successors, syntax and conservation rejections, escrow fund/release/refund with payouts, mint with a read-only capability; with and without the wasm interpreter); no randomized differential suite | Phase 3 |
| **P6** | **Plaintext non-disclosure** | No key or value plaintext outside the chunks a transition touches appears in its witness, and no neighbouring key or value appears in an inclusion proof. | none | Phase 3 |

ID P5 is not used: Chronolog's fold owns fault resumption ([Spec 02 §5.2](02-TEMPORAL-SEMANTICS.md)).

Mutation targets and the assertion meant to catch each (this repository has no mutation runner, so none is confirmed): a value byte changed in `node-tables.ts` only (the builtin-vs-Node root comparison in `prolly-parity.test.ts`); a witness missing one node (the forgeries in `witness.test.ts`, `WITNESS_INCOMPLETE`); a consumed marker without `authorTimeMs` (the GV-07 tables root against Lean's).

### 5.2 Gates

Gates must give bit-identical roots and proof hashes on Node.js, Chromium and Cloudflare Workers (`workerd`).

| Gate | Phase | Workload | Criterion | Test |
| :--- | :---: | :--- | :--- | :--- |
| **G2 — Large-state read proofs** | Phase 3 | 100,000 objects and 100,000 consumed markers | Median inclusion proof ≤ 1.5 KiB, median absence proof ≤ 2.0 KiB, verify < 1.0 ms. | none |
| **G3 — Witness budget** | Phase 3 | 2-in/2-out transfer at 100,000 objects, plus adversarial chunk-boundary runs | Complete witness ≤ 48 KiB median / ≤ 64 KiB p95; `verifyStep` ≤ 10 ms. Over `maxWitnessBytes`: `WITNESS_BUDGET_EXCEEDED`. | partial: `conformance/witness.test.ts` (the byte cap at exactly the witness size and one byte below) |
| **G5 — Differential equivalence** | Phase 3 | ≥ 10,000 randomized transition sequences (splits, merges, fresh outputs, successors, revocations, double spends) | 0 divergences between `executeTransition` on the full state and `verifyStep`; 0 byte differences across runtimes. | none |
| **G6 — Witness completeness fails closed** | Phase 3 | Drop any node or program, change a node's bytes, change the pre-state root | 100% refusal (`WITNESS_INCOMPLETE`, `CAS_HASH_MISMATCH`, `ERR_PRESTATE_HEADER_MISMATCH`); 0 false acceptances. | partial: `conformance/witness.test.ts` (each node dropped, a changed byte, no nodes, no programs, a wrong program, another root) |

IDs G1 and G4 are not used: author heads are Chronolog's register, and checkpoint cold boot is Spec 02 `TS-07`.
