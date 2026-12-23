# 05 — The Ledger's State

What a ledger keeps, byte by byte: its tables, their root, how they lie in content nodes, what a ledger starts from, and how it is read. Whoever holds only the root can be shown a row, or that there is none, and can run a transition again.

The tree itself is Chronolog's (`docs/STATE_TREE.md` there, §8 is its format, `chronolog/state-tree/v1`). The messages between host and module are in [11-BATCH-PROGRAMS.md](11-BATCH-PROGRAMS.md). The records in the rows are in [Spec 03](03-RESOURCES-AND-AUTHORITY.md). Lean has the same layout (`LedgerState.tables`, `StateTreeRows.lean`).

**Three rules for names.**

* A **domain id** is what Chronolog allows: `^[A-Za-z0-9][A-Za-z0-9._:-]{0,127}$`, so 1 to 128 characters of ASCII. This holds wherever a ledger reads one: in an intent, a statement, an object, a definition, an import, a source, a genesis. Anything else does not decode.
* **CBOR** means the Strict Ledger CBOR of [Spec 00 §2](00-CHRONOLOG-REFACTORS.md): one spelling for each value.
* An **amount** is a byte string of 32 bytes, the highest first.

## 1. The tables

**The state is a map of exactly twelve entries**, one for each table. The key is the table's name as a text step. All twelve are always there, also when empty, so nobody ever has to show that a table is missing. **A table is a map from byte strings to byte strings**: the row's key as a bytes step, and the row. So a row is at the path `[text name, bytes key]`, two steps deep, and nothing is deeper.

**A row is a plain byte string**: the CBOR of its record. A program's row is its canonical bytes themselves, not wrapped once more.

| Table | Key | Row |
|---|---|---|
| `objects` | object id | `VersionedObject`, the live version |
| `accounts` | principal ‖ resource | `AccountRecord { balance }`. No row when the balance is 0 |
| `rows` | none: the topic `row/<id>` has just this one | `{ laid: { terms, form }, owner, resourceId, amount }`, with the names and the day filled in ([Spec 17 §2](17-LAWS.md)). No row when nothing is left |
| `consumed` | CBOR of `[object id, version]` | `ConsumedMarker { txId, factId, object, authorTimeMs }`, with the hash of the object's bytes |
| `definitions` | resource id | `ResourceDescriptor` |
| `supply` | resource id | `SupplyRecord { resourceId, circulating, totalBurned, totalMinted }`. Always there once the resource is defined |
| `units` | resource ‖ unit | `UnitMarker { mintTxId }`. It outlives a burn |
| `grants` | object id of the capability | `GrantRecord` |
| `programs` | the program's reference | the program |
| `imports` | actor ‖ import id | `ImportMarker { atMs, txId, sourceLogId, sourceDomainId }` |
| `requests` | request key | `Receipt { txId, outcomeDigest }` |
| `receipts` | plan id | the same |
| `intentions` | Chronolog's effect id | `{ id, topic, payload }` |

**How large, how old, how secret.** *Greatest* is the most bytes a row can have. *Changes* says whether somebody else can change a row that a transaction has named beforehand; together they decide what a step counts for it ([Spec 07 §7.2](07-DISPUTES.md)).

| Table | Greatest | Changes | Can its keys be guessed? |
|---|---:|---|---|
| `objects` | 14,209 | Yes: a shared or guarded object, by whoever uses it first. Never under one version | No. An id is a hash over the transaction that made it |
| `accounts` | 43 | Yes: anyone can pay in | **Yes**, by whoever knows a member and a resource |
| `rows` | 722 | Yes: whoever its terms let take from it | No. An id is a hash over the transaction that laid it |
| `consumed` | 144 | Never, once there | By whoever knows the object. It tells that the object was used, and in which version |
| `definitions` | 534 | Never, once there | By whoever knows the asset |
| `supply` | 184 | Yes: by whoever may mint or burn | By whoever knows the asset |
| `units` | 44 | Never, once there | **Yes**, if an issuer numbers their units |
| `grants` | 590 | Yes: a use, also of one with the same ancestor, and a revocation | No |
| `programs` | 32,768 | Never, once there | **Yes**: the kit's contracts are known to all, so this tells which are used |
| `imports` | 245 | Never, once there | By whoever knows both sides |
| `requests` | 88 | Never, once there | No, if the `commandId` is random. A chosen text can be |
| `receipts` | 88 | Never, once there | No, if the plan has a random `commandId`. **Without one, yes**, where it only moves money between accounts: few fields are left to try |
| `intentions` | the text a contract hands on | Never, once there | Only by whoever knows the request that wrote it |

> **The table `imports` is going to change.** A signed state of another ledger will be brought once and named by the imports that use it, and what was used will take less room. Nothing should be built on its present form.

A test makes the greatest row of each table and one that is larger by a byte, which the rules refuse.

**So every request has a random `commandId`** of 32 bytes. The kit sets one. Where a request must be repeatable from another device, its id is made from a secret of the person, never from words alone.

**What "not there" shows.** The proof that a row is missing often ends at the row that stands nearest. It shows that row's *place*, the hash of its key, and a digest of what it holds. In a private ledger the digest is blinded and says nothing. The place is not: whoever can guess the key can hash it and compare. So somebody outside may learn that one other row exists. Which one is chance, as long as the asker has no say in the key.

* **The maker of a proof has to allow it** (`neighbours: true`), or the module answers with the fault `neighbours`. A caller must not set it as a default: for a member's own device it costs nothing, for an answer to a stranger it is a decision.
* **Every step shows neighbours**, since it puts in a receipt. So whoever hands out the evidence of a step allows them always. It tells a home at most one place more for each row that was missing, put in or taken away.
* **What a private ledger should not answer to strangers:** absence in `accounts`, `units` and `programs`. Absence in `imports` ("this was never used") is what exits need, and its keys are hashes that only the parties know.

**No list can be asked of the tree.** It keeps no order but that of the hashes. A device follows the state with `changes` and keeps a table of its own (§5).

## 2. The root

**The ledger's root is the digest at the place of its topic** in the domain's one tree, `[text "topic/<name>"]`. It is `domainStateRoot` wherever this ledger says so.

* In a public log it is the digest of the map of tables, the same as if it stood alone.
* In a private one it is the blinded digest of that place. The host gives the module that place's own pairs of keys (`keys` in Spec 11), so the module never holds the domain's.

So an answer to another log is one path: domain, topic, table, row. The evidence of a step starts at the ledger's root and is two steps deep.

The root names neither log nor domain. Whoever trusts one knows from elsewhere which ledger it is of.

**What a transition writes** is part of the rules, since in a private ledger the root depends on it (Spec 11 §4, "What counts as written"): each row that differs before and after the whole transition, and no other.

**The way to the tables costs at most 2,020 bytes** in the evidence of a step, however many rows it is for. This is `C` in Spec 07 §7.2. The names are fixed, so the shape of the upper map is too:

| | Bytes |
|---|---:|
| The witness: 1 for the form, 41 for the top, 26 inner nodes, 15 empty parts, 74 for each of the twelve tables | 971 |
| The keys of these 13 places: 37 each, with 60 for the steps' heads and 92 for the names | 633 |
| A second secret for each, where the last write was under an earlier key | 416 |

A test computes it from the names.

## 3. How the tables lie in content nodes

Only the module reads and writes these bytes, and **no root and no outcome depends on how the tree is cut**. They are fixed here so that a later version of the module can read what an earlier one wrote.

A node is one part of the tree, written out down to where the next nodes begin. Numbers are little-endian. `[k]` is there in a private state only: 4 bytes, the number of the state key under which the place was last written.

```text
node:             1 ‖ part of a map                            any node but the top one
                  2 ‖ place                                    the top node: the ledger's root
place:            [k] ‖ 1 ‖ length (4) ‖ bytes                 a row
                  [k] ‖ 5 ‖ length (4) ‖ 0 ‖ digest (32), for each piece
                                                               a row of more than 4,096 bytes. Each piece is a node by itself
                  [k] ‖ 3 ‖ count (8) ‖ part of a map          the ledger, or a table; nothing after the count if it is 0
part of a map:    0 ‖ digest (32)                              in the next node below
                  7                                            empty
                  8 ‖ length (4) ‖ the key's step ‖ place      an entry, with its key and not only the hash of it
                  9 ‖ left part ‖ right part
piece:            3 ‖ the piece's bytes
```

* **The links of a node** are the nodes for each `0 ‖ digest` in it, in the order in which they stand there.
* A node is loaded only if the digests made from it, with the secrets of its places, lead to the digest that the node above names. A wrong key number gives other digests, so such a node is *missing*.
* The rules of `STATE_TREE.md` §8.7 for parts of a map hold here too: no empty part beside an entry or beside another empty one, no more than 256 turns, an entry only where its place belongs.
* **How this module cuts:** a part's size is its bytes as above, with 64 for each part that lies in a node of its own. From below, each part of at most 4,096 whose next part above has more becomes a node; then the same again with those as nodes, until all of it fits. So the cut follows from the content.
* It reads any other cut as well. A node of more than 8,192 bytes, or one that does not read, is *missing*.

## 4. What a ledger starts from

A binding names a genesis and never a state. `start` makes the first root from it, on every device, so nobody can start a ledger with value nobody issued. The same genesis is right in every log, since it never says which log it is in.

A **genesis** is CBOR with one addition, a **name** in place of a value (below):

```text
{ accounts:  [ { amount, owner, resourceId } ],
  objects:   [ { datum, ownership, resources, capability } ],
  programs:  [ bytes ],
  resources: [ { issuer, salt, kind, displayDecimals, maxSupply, supplyPolicy, policyPredicateRef, metadataDigest } ] }
```

The fields mean what they do in Spec 03. `datum` is a value here and not bytes. What follows from the rest is left out, and the module fills it in: an object has version 0 and belongs to this domain, a resource has its id and origin, a shared guard names this domain.

**Everything has an id before anything is read.** With `genesis = SHA-256("chronolog-ledger/genesis/v1" ‖ log ‖ framed(domain))`, where `framed` puts the length in 4 bytes, the highest first, before the text:

* object `i` has the id `freshObjectId(genesis, i)`, as if the genesis were a transaction and the object its output `i`;
* `genesis` is also the `createdTxId` of each object and the `mintTxId` of each unit.

**A name** is CBOR tag 1,279,607,879 (`LEDG` in ASCII) around a list:

| Name | Stands for |
|---|---|
| `["creator"]` | the principal id of the key that made the log |
| `["account", i]` | the principal of the accounts of genesis object `i` |
| `["object", i]` | the id of genesis object `i` |
| `["resource", j]` | the id of genesis resource `j` |
| `["log"]` | the log's id |
| `["domain"]` | the domain's id, as text |
| `["domainHash"]` | `SHA-256` of that text, as contracts keep it |

* A name may stand for any value inside `objects`, `accounts` and `resources`, also in the data of a contract, and never for a key of a map or inside a byte string. An `issuer` may not be a `resource`, since the id of a resource is made from its issuer.
* The tag around anything else, a number outside the list, and any other tag are refused.
* So an asset whose issuer is a treasury in the same genesis needs no key at all: its `issuer` is `["account", i]`.

**The order:** the ids of the objects, then those of the resources, then all names, then the ledger's own lists are sorted (the resources of an object, the units of an entry, the ids in a capability), and only then the limits and rules of Spec 03 are checked on what came out, among them the sizes. In a contract's data nothing is sorted. **Contracts and their readers therefore take members and options in any order** and refuse only what is there twice.

**What cannot stand in a genesis:** a hash over something that has a name in it. Nobody can write it down before the log exists. That concerns checked vaults, whose terms hold the hash of the other ledger's rules, and those name this log. A vault is opened by a transaction.

`start` is `refused` with the code of the first rule that is broken, or `genesis:malformed`. All devices come to the same.

A genesis has at most 16 MiB. A test starts the same one in many logs, and the kit reads every contract in each.

## 5. How a ledger is configured and read

**The config** is CBOR, and everything in it holds for as long as the binding does. An intent names the hash of module and config, so a change of either never turns what somebody signed into something else ([12-CHANGING-THE-PROGRAM.md](12-CHANGING-THE-PROGRAM.md) §6):

```text
{ format: "chronolog-ledger/config/1", maxFuel, programs: "open" | "genesis", sources: [ ImportSource ], checkable: null | { home: { logId, domainId } } }
```

`maxFuel` is at least 1, and at most 4,000,000 if `checkable` is there. `sources` are sorted by their bytes, each once, and none is this ledger. It says nothing about the log this ledger is in, its members or their roles.

**A payload** is the CBOR of `{ evidence, transaction }`. `transaction` is the bytes of a `Transaction` (Spec 07), and they are what a step commits to. `evidence` is a list of at most 16 byte strings and belongs to no commitment. The bytes that a transition counts (Spec 03 §2.2) are those of `transaction`, and those of the evidence at their own price. This form is offered as `ledger/transaction/1`.

**`ledger/read/1`.** The question is a list, and the answer a list of the same length, so a screen is one call. Each is about the root that the host chose. `null` means there is none.

| `kind` | Asked by | Answer |
|---|---|---|
| `object` | `objectId` | the live object |
| `consumed` | `objectId`, `version` | its marker |
| `balance` | `owner`, `resourceId` | an amount, 0 without a row |
| `row` | `rowId` | the row, as long as something is left in it |
| `resource` | `resourceId` | `{ definition, supply }` |
| `grant` | `objectId`, `timeMs` | `{ grants, left }`: its record and then its ancestors' from the nearest up, and the most a transaction at that time could still use of it under all their limits, `null` if there is none |
| `request` | `signers`, `commandId` | the receipt of the transaction that had it |
| `receipt` | `planId` | its receipt |
| `import` | `actor`, `importId` | its marker |
| `program` | `program`, its reference, and `bytes`, whether to send them | the bytes, or true |
| `intention` | `effectId` | the intention |
| `unit` | `resourceId`, `unit` | its marker |
| `limits` | | what a transaction must keep: `maxFuel`, whether programs are `open`, whether the ledger is `checkable`, and the rules' own bounds by name |

An unknown `kind` is the fault `interface`.

**`ledger/rows/1`** is what `changes` answers in. A row's `value` is the CBOR of `{ key, row }`: `key` is a list of the parts of its key (`[owner, resourceId]` for an account), and `row` the record, or for a program its bytes. It is filed under these labels, each with a list of 32-byte values:

| Label | Which rows | Value |
|---|---|---|
| `owner` | objects, accounts | who may use it: the principal, or none for a guarded object |
| `contract` | objects | the program that guards it |
| `grantor` | objects with a capability | whose value it may spend, or for whom it acts |
| `asset` | objects, accounts, definitions, supply, units | every resource in it, and those its capability names |
| `named` | objects with a guard | every 32-byte string in its data |

`named` finds the offers and holds that concern a person or an object, for any contract, also one that nobody here knows. It may find too much, and whoever reads the terms sees that.

## 6. Showing a row, and showing a step

**A row** is shown by a witness of the tree for its path. Whoever holds the root reads the row, or that there is none, or that the witness does not show it.

**A step** is shown by the witness of all that it read, the transaction, and in a private ledger the keys of its one edit (Spec 11, `judge`). Whoever holds the root before it runs the rules on that, and gets the outcome and the root after it. Nothing else is needed but what every replica knows from the fact: its id, its time and Chronolog's name of the request.

**What an answer is worth.** An edit through a witness gives a root, is `refused`, or finds something `missing`.

* `refused` is a verdict: the whole state refuses it too.
* `missing` is none. It only says that the witness is too small. In a dispute it counts against whoever had to bring it, never against the transaction.
* A witness can be too small and wrong at once. Which of the two a reader reports is open, so nobody may decide anything by that difference. Neither is ever "accepted" or "not there".

**What a judge asks of a step of a private ledger,** with the keys its signer handed over:

1. Are the keys the ones the signer committed to with the step?
2. Do they cover the edit? If not, that is the signer's own fault: they can ask that themselves before they sign.
3. Does the step give the claimed root? A refusal here is the refusal of the public edit, whoever made the keys (`private_verdict` in Lean), so the signer cannot blame them.

**A row of more than 4,096 bytes** stands in a witness with its length and root only, never with its bytes. They come beside the witness and are checked against both. A reader must not take "long" for "missing".

A witness of a public ledger discloses the rows it opens, how many rows their tables have, and places and digests of neighbours. In a private one the digests say nothing.

## 7. Checkpoints and missing content

* Chronolog's checkpoint has the root of the domain's tree and the nodes below it. A device that opens a log starts there and loads nodes when they are asked for.
* A node that a device lacks, or that is not the one asked for, delays the ledger. It is never an outcome.
* A transition whose own content is missing waits in the same way. What a transaction carries is part of it, so that concerns nothing but the log's facts and nodes.

## 8. What is proved, and what is tested

| | |
|---|---|
| Two states with one root have the same rows, unless somebody found a collision | Lean, `StateTreeRows.lean`, `StateTreeSound.lean` |
| What a witness shows is what the state has; what it leaves out is `missing` | Lean, `StateTreeJudge.lean` |
| A private edit gives the private form of what the public edit gives | Lean, `StateTreeBlind.lean` |
| The three implementations make the same roots, witnesses and hashes of keys, for all tables, public and private | Vectors, `conformance/ledger-state.test.ts` |
| Other cuts into nodes, other cuts into batches, a warm instance and a cold one change nothing | Tests, at random |
| No row is larger than §1 says; the way to the tables is what §2 says | Tests |
| A genesis gives the same ledger, but for the ids, in every log | A test over many log ids |
| A domain id of 128 characters is read and one of 129 is not, in every place | Vectors |
