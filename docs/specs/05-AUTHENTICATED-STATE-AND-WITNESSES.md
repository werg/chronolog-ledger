# 05 — The Ledger's State

What a ledger keeps, byte by byte: its tables, their root, how they lie in content nodes, what a ledger starts from, and how it is read. Whoever holds only the root can be shown a row, or that there is none, and can run a transition again.

The tree itself is Chronolog's (`docs/STATE_TREE.md` there, §8 is its format, `chronolog/state-tree/v1`). The messages between host and module are in [11-BATCH-PROGRAMS.md](11-BATCH-PROGRAMS.md). The records in the rows are in [Spec 03](03-RESOURCES-AND-AUTHORITY.md). Lean has the same layout (`LedgerState.tables`, `StateTreeRows.lean`).

**Three rules for names.**

* A **domain id** is what Chronolog allows: `^[A-Za-z0-9][A-Za-z0-9._:-]{0,127}$`, so 1 to 128 characters of ASCII. This holds wherever a ledger reads one: in an intent, a statement, a definition, an import, a genesis. Anything else does not decode.
* **CBOR** means the Strict Ledger CBOR of [Spec 00 §2](00-CHRONOLOG-REFACTORS.md): one spelling for each value.
* An **amount** is a byte string of 32 bytes, the highest first. A stored balance is the one exception (§1).

## 1. Topics, tables and rows

**The state is a map from topic names to topics.** A topic that nothing lies in has no entry. Its name is `<kind>/<64 lowercase hex>`, with the kinds `account`, `admitted`, `asset`, `member`, `program`, `row` and `supply`.

**A topic is a map from byte strings to rows**, with a root of its own. The key is one byte for the table and then the row's key there. So all tables of a topic lie in one map, and none has to be shown to be empty. Only `marks/even` and `marks/odd` are maps of their own under their byte, so that one write empties them.

**A row is a plain byte string**: the CBOR of its record. A balance is its 16 bytes, the lowest first, and a program its canonical bytes, neither wrapped once more.

| Table | Byte | In | Key | Row |
|---|---:|---|---|---|
| `balances` | 1 | account | asset | 16 bytes. No row at 0 |
| `definitions` | 2 | asset | none | `ResourceDescriptor` |
| `seat` | 3 | account | none | the seat's number, 4 bytes, and until when in ms, 8 bytes, each the lowest first ([Spec 20 §2.5](20-FOUNDATION-COMPLETENESS.md)) |
| `marks` | 4 | account, supply | the mark, below | `Marked { txId }` |
| `marks/even` | 5 | account | the same, and under the empty key the number of the period | the same |
| `marks/odd` | 6 | account | the same | the same |
| `programs` | 7 | program | none | the program |
| `rows` | 8 | row | none | `LaidRow`, with the names and the day filled in ([Spec 17 §2](17-LAWS.md)). No row when nothing is left |
| `state` | 9 | account of a thing | what the program chose, 1 to 64 bytes. Under the empty key, which program the thing has | what the program wrote, 1 to 4,096 bytes. A program's id, 32 bytes |
| `supply` | 10 | supply | none | `SupplyRecord { circulating, totalBurned, totalMinted }` |
| `admitted` | 11 | admitted | none, or 1 and a checker's id | [Spec 17](17-LAWS.md) |
| `work` | 12 | member | none | the window's number and what is used in it, 8 bytes each, the lowest first |
| `agreed` | 13 | account | none | the number after the highest one of a fee that was used, 8 bytes, the lowest first, then 8 bytes of the same kind with a bit for each of the 64 before it that was used, the lowest bit for the highest |
| `frozen` | 14 | frozen | none | `{ atMs, owner, reason, resourceId }`: since when this holder is frozen in this asset, and why ([Spec 13 §12](13-people.md)). No row while they aren't |

**The key of a mark** is one byte for its kind and then its parts: `0 ‖ once id`, `2 ‖ unit`. The byte is there because people choose the ids of what they carry out.

**A mark with a time goes.** The first four bytes of a `once` id are a minute. Its period is that minute divided by 46,080, which is 32 days. Even periods lie in `marks/even`, odd ones in `marks/odd`. Nobody can try anything more than a period ahead, so whenever the first mark of a new period comes, everything in its table is long over, and the table is emptied. An account thus keeps the marks of about two months, however old it is.

**How large, how old, how secret.** *Greatest* is the most bytes a row can have. *Changes* says whether somebody else can change a row that a transaction has named beforehand; together they decide what a step counts for it ([Spec 07 §7.2](07-DISPUTES.md)).

| Table | Greatest | Changes | Can its topic or key be guessed? |
|---|---:|---|---|
| `balances` | 17 | Yes: anyone can pay in | **Yes**, by whoever knows a member and an asset |
| `definitions` | 486 | Never | By whoever knows the asset |
| `marks` | 40 | Never, once there | Of an intention, no, if its id is random. Of a unit, **yes**, if an issuer numbers them |
| `frozen` | 141 | Yes: by the asset's freezer | By whoever knows the holder and the asset |
| `programs` | 262,144 | Never | **Yes**: the kit's contracts are known to all, so this tells which are used |
| `rows` | 722 | Yes: whoever its terms let take from it | No. An id is a hash over the transaction that laid it |
| `state` | 4,099 | Yes, by whatever lets its program change it | Often: whoever knows the thing and its program knows what its rows are called. So names in it are random where they are nobody else's business |
| `supply` | 138 | Yes: by whoever may make or destroy some | By whoever knows the asset |

A test makes the greatest row of each table and one that is larger by a byte, which the rules refuse.

**So every `once` id is random** after its first four bytes. The kit makes it so. Where something must be repeatable from another device, its id is made from a secret of the person, never from words alone.

**What "not there" shows.** The proof that a row is missing often ends at the row that stands nearest. It shows that row's *place*, the hash of its key, and a digest of what it holds. In a private ledger the digest is blinded and says nothing. The place is not: whoever can guess the key can hash it and compare. So somebody outside may learn that one other row exists. Which one is chance, as long as the asker has no say in the key.

* **The maker of a proof has to allow it** (`neighbours: true`), or the module answers with the fault `neighbours`. A caller must not set it as a default: for a member's own device it costs nothing, for an answer to a stranger it is a decision.
* **Every step shows neighbours**, since it puts in a mark. So whoever hands out the evidence of a step allows them always.
* **What a private ledger should not answer to strangers:** absence of accounts, balances, units and programs. Absence of a deposit in the other ledger's `claims` is what the way out needs, and its name is 32 random bytes that only the parties know.

**No list can be asked of the tree.** It keeps no order but that of the hashes. A device follows the topics it cares for with `changes` and keeps a table of its own (§5).

## 2. The roots

**A topic's root** is the digest at its place in the domain's one tree, under its name. A transaction needs the topics it names and no other, so that is what a host loads, and what a step shows ([Spec 14](14-TOPICS.md)).

**The ledger's root** is that of the map of all topics. It is `domainStateRoot` wherever this ledger says so.

* In a public log it is the digest of that map, the same as if it stood alone.
* In a private one it is the blinded digest. The host gives the module the keys of the places it works at (`keys` in Spec 11), so the module never holds the domain's.

So an answer to another log is one path: topic, row. The root names neither log nor domain. Whoever trusts one knows from elsewhere which ledger it is of.

**What a transition writes** is part of the rules, since in a private ledger the root depends on it (Spec 11 §4, "What counts as written"): each row that differs before and after the whole transition, and no other.

**What a way costs.** The way to a topic takes at most 9,300 bytes in the evidence of a step, that to a row 9,030, and then the row. Both are for a tree crowded at each of its 256 levels, so nobody can make a step larger by what they keep beside it (`crates/ledger/src/size.rs`). A step has at most 512 KiB in all.

## 3. How the tables lie in content nodes

Only the module reads and writes these bytes, and **no root and no outcome depends on how the tree is cut**. They are fixed here so that a later version of the module can read what an earlier one wrote.

A node is one part of the tree, written out down to where the next nodes begin. Numbers are little-endian. `[k]` is there in a private state only: 4 bytes, the number of the state key under which the place was last written.

```text
node:             1 ‖ part of a map                            any node but the top one
                  2 ‖ place                                    the top node: the topic's root
place:            [k] ‖ 1 ‖ length (4) ‖ bytes                 a row
                  [k] ‖ 5 ‖ length (4) ‖ 0 ‖ digest (32), for each piece
                                                               a row of more than 4,096 bytes. Each piece is a node by itself
                  [k] ‖ 3 ‖ count (8) ‖ part of a map          a topic, or its marks of one period; nothing after the count if it is 0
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
{ accounts:  [ { amount, owner, resourceId, unit } ],
  things:    [ { program, state: [ { key, value } ] } ],
  programs:  [ bytes ],
  resources: [ { issuer, salt, kind, displayDecimals, maxSupply, mintedBy, metadataDigest } ] }
```

The fields mean what they do in Specs 03 and 04. `program` is a program's id, and `value` a CBOR value here and not bytes. What follows from the rest is left out, and the module fills it in, such as an asset's id and origin. This is the one place where a thing gets a state that its program didn't write.

**Everything has an id before anything is read.** With `genesis = SHA-256("chronolog-ledger/genesis/v1" ‖ log ‖ framed(domain))`, where `framed` puts the length in 4 bytes, the highest first, before the text:

* thing `i` has the id `thingId(genesis, i)`, as if the genesis were a transaction and the thing began with its ask `i`;
* `genesis` is also the `txId` in the mark of each unit.

**A name** is CBOR tag 1,279,607,879 (`LEDG` in ASCII) around a list:

| Name | Stands for |
|---|---|
| `["creator"]` | the principal id of the key that made the log |
| `["thing", i]` | the id of genesis thing `i`, which is also its account |
| `["resource", j]` | the id of genesis resource `j` |
| `["log"]` | the log's id |
| `["domain"]` | the domain's id, as text |

* A name may stand for any value inside `things`, `accounts` and `resources`, also in a thing's state, and never for a key of a map or inside a byte string. Within `resources` no name may be a `resource`, since an asset's id is made from all that is said of it.
* The tag around anything else, a number outside the list, and any other tag are refused.
* So an asset whose issuer is a treasury in the same genesis needs no key at all: its `issuer` is `["thing", i]`.

**The order:** the ids of the things, then those of the resources, then all names, and only then the limits and rules of Specs 03 and 04 are checked on what came out, among them the sizes. In a thing's state nothing is sorted. **Programs and their readers therefore take members and options in any order** and refuse only what is there twice.

**What cannot stand in a genesis:** a hash over something that has a name in it. Nobody can write it down before the log exists. That concerns a watch, whose terms hold the hash of the other ledger's rules, and those name this log. It is opened by a transaction.

`start` is `refused` with the code of the first rule that is broken, or `genesis:malformed`. All devices come to the same.

A genesis has at most 16 MiB. A test starts the same one in many logs, and the kit reads every thing in each.

## 5. How a ledger is configured and read

**The config** is CBOR, and everything in it holds for as long as the binding does. An intent names the hash of module and config, so a change of either never turns what somebody signed into something else ([12-CHANGING-THE-PROGRAM.md](12-CHANGING-THE-PROGRAM.md) §6):

```text
{ format: "chronolog-ledger/config/1", maxFuel, programs: "open" | "genesis", checkable: null | { home: { logId, domainId } } }
```

`maxFuel` is at least 1, and at most 4,000,000 if `checkable` is there. It says nothing about the log this ledger is in, its members or their roles, and nothing about other ledgers: whom to believe is up to whoever relies on it ([Spec 06 §1](06-COMPOSITION-AND-MINIMAL-CORE.md)).

**A payload** is the CBOR of `{ evidence, transaction }`. `transaction` is the bytes of a `Transaction` (Spec 07), and they are what a step commits to. `evidence` is a list of at most 16 byte strings and belongs to no commitment. The bytes that a transition counts (Spec 03 §2.2) are those of `transaction`, and those of the evidence at their own price. This form is offered as `ledger/transaction/1`.

**`ledger/read/1`.** The question is a list, and the answer a list of the same length, so a screen is one call. Each is about the root that the host chose. `null` means there is none.

| `kind` | Asked by | Answer |
|---|---|---|
| `balance` | `owner`, `resourceId` | an amount, 0 without a row. A unit is asked for as the asset it is (Spec 03 §1.2) |
| `row` | `rowId` | the row, as long as something is left in it |
| `state` | `thing`, `rowKey` | a row of its state; under the empty key which program it has, and null if there is no such thing |
| `resource` | `resourceId` | `{ definition, supply }` |
| `mark` | `topic`, `mark` | `{ mark, known }`: the mark, or null. `known` is false when marks of its time have made place for later ones: then nobody can tell from the state whether it was carried out |
| `frozen` | `owner`, `resourceId` | since when and why they are frozen in it, or null. A unit is asked for as the asset it is |
| `program` | `program`, its id, and `bytes`, whether to send them | the bytes, or true |
| `limits` | | what a transaction must keep: `maxFuel`, whether programs are `open`, whether the ledger is `checkable`, and the rules' own bounds by name |

An unknown `kind` is the fault `interface`.

**`ledger/rows/1`** is what `changes` answers in. A row's `value` is the CBOR of `{ key, row }`: `key` is the id in the topic's name, and then the row's key there if it has one (`[owner, resourceId]` for a balance), and `row` the record, or for a program its bytes. It is filed under these labels, each with a list of 32-byte values:

| Label | Which rows | Value |
|---|---|---|
| `owner` | balances, laid rows | who has it |
| `thing` | rows of state | whose it is |
| `program` | the row that says which program a thing has | the program |
| `asset` | balances, laid rows, definitions, supplies, marks of units | the assets it is of |
| `price` | laid rows | what the owner is paid in |
| `named` | rows of state, laid rows | every 32-byte string in the value; whom the terms name |

`named` finds what concerns a person or a thing, for any program, also one that nobody here knows. It may find too much, and whoever reads the terms sees that.

## 6. Showing a row, and showing a step

**A row** is shown by a witness of the tree for its path. Whoever holds the root reads the row, or that there is none, or that the witness does not show it.

**A step** is shown by the witness of all that it read, the transaction, and in a private ledger the keys of its one edit (Spec 11, `judge`). Whoever holds the root before it runs the rules on that, and gets the outcome and the root after it. Nothing else is needed but what the step shows of its entry ([Spec 07 §3.1.1](07-DISPUTES.md)) and its time.

**What an answer is worth.** An edit through a witness gives a root, is `refused`, or finds something `missing`.

* `refused` is a verdict: the whole state refuses it too.
* `missing` is none. It only says that the witness is too small. In a dispute it counts against whoever had to bring it, never against the transaction.
* A witness can be too small and wrong at once. Which of the two a reader reports is open, so nobody may decide anything by that difference. Neither is ever "accepted" or "not there".

**What a judge asks of a step of a private ledger,** with the keys its signer handed over:

1. Are the keys the ones the signer committed to with the step?
2. Do they cover the edit? If not, that is the signer's own fault: they can ask that themselves before they sign.
3. Does the step give the claimed root? A refusal here is the refusal of the public edit, whoever made the keys (`private_verdict` in Lean), so the signer cannot blame them. That is proved for a state whose places stand under different keys too, as they do once the readers had to change theirs.

**A row of more than 4,096 bytes** stands in a witness with its length and root only, never with its bytes. They come beside the witness and are checked against both. A reader must not take "long" for "missing".

A witness of a public ledger discloses the rows it opens, how many rows their topics have, and places and digests of neighbours. In a private one the digests say nothing.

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
| The three implementations make the same roots, witnesses and hashes of keys, for all tables, public and private | Vectors, `conformance/state-tree.test.ts` |
| The ledger comes to the recorded root after each step of every vector | `conformance/state-roots.test.ts` |
| Other cuts into nodes, other cuts into batches, a warm instance and a cold one change nothing | Tests, at random |
| No row is larger than §1 says; no way costs more than §2 says | Tests |
| A genesis gives the same ledger, but for the ids, in every log | A test over many log ids |
| A domain id of 128 characters is read and one of 129 is not, in every place | Vectors |
