# 05 — The Ledger's State

What a ledger keeps, byte by byte: its tables, their root, what a ledger starts from, and how it is read. Whoever holds only the root can be shown a row, or that there is none, and can run a transition again.

The tree itself is Chronolog's (`docs/STATE_TREE.md` there, §8 is its format, `chronolog/state-tree/v1`). The messages between host and module are in [11-BATCH-PROGRAMS.md](11-BATCH-PROGRAMS.md). The records in the rows are in [Spec 03](03-RESOURCES-AND-AUTHORITY.md). Lean has the same layout (`LedgerState.tables`, `StateTreeRows.lean`).

**Three rules for names.**

* A **domain id** says where a ledger stands: the name of a topic in the tree of its log, or `/` for the root. It is `/`, or parts of 1 to 64 of `[A-Za-z0-9._-]`, none of them `.` or `..`, with a `/` between them. In all it has at most 256 characters: Chronolog makes no topic with a longer name than 512, and the ledger's longest add some 150. The names of the ledger's own topics (§1) follow after it and a `/` in the state of the log, and its program is told them without. This holds wherever a ledger reads one: in an intent, a statement, a definition, an import, a genesis. Anything else does not decode.
* **CBOR** means the Strict Ledger CBOR of [Spec 00 §2](00-CHRONOLOG-REFACTORS.md): one spelling for each value.
* An **amount** is a byte string of 32 bytes, the highest first. A stored balance is the one exception: a number (§1).

## 1. Topics, tables and rows

**The state is a map from topic names to topics.** A topic that nothing lies in has no entry. Three layers keep one ([07 §8.1](07-DISPUTES.md)), and each writes only its own:

| Layer | Its topics |
|---|---|
| the rules | `frozen/<id>` |
| the money book | `book`, and below it `book/account/<id>`, `book/asset/<id>`, `book/row/<id>`, `book/supply/<id>` |
| each contract | `book/thing/<id>`, and what it begins below that |

`<id>` is 64 lowercase hex digits. A program is told the names below its own topic, so the book says `account/<id>`. In a topic with a program of its own, Chronolog keeps beside its rows which one that is.

**A topic is a map of its tables.** A table stands under its name and is a map from the row's key to the row. A kind of row of which a topic has just one stands under the table's name itself. So a table can be shown to be empty or emptied in one write, which is why the marks with a time lie in `marks/even` and `marks/odd`.

**A row is a byte string**: the CBOR of its record. **A contract has no tables:** its rows stand at the top of its topic, each under its key, and are bytes that only it understands. **A balance is an amount of Chronolog's trees**, a plain number that others may add to without looking. Its name says so in every path (`docs/STATE_TREE.md` §1 there, `crates/book/src/paths.rs`), so nothing else ever stands in its place.

| Table | In | Key | Row |
|---|---|---|---|
| `balances` | account | asset | a number. No row at 0 |
| `definitions` | asset | none | `ResourceDescriptor` |
| `marks` | account, supply | the mark, below | `Marked { txId }` |
| `marks/even` | account | the same, and under the empty key the number of the period | the same |
| `marks/odd` | account | the same | the same |
| `rows` | row | none | `LaidRow`, with the names and the day filled in ([Spec 17 §2](17-LAWS.md)). No row when nothing is left |
| none | thing | what the contract chose, 1 to 64 bytes | what the contract wrote, 1 to 4,096 bytes |
| `supply` | supply | none | `SupplyRecord { circulating, totalBurned, totalMinted }` |
| `frozen` | frozen | none | `{ atMs, owner, reason, resourceId }`: since when this holder is frozen in this asset, and why ([Spec 13 §6](13-people.md)). No row while they aren't |

**Programs are no rows.** They are content of the log, under their hash, and Chronolog keeps each for as long as a topic goes by it.

**The key of a mark** is one byte for its kind and then its parts: `0 ‖ once id`, `2 ‖ unit`. The byte is there because people choose the ids of what they carry out.

**A mark with a time goes.** The first four bytes of a `once` id are a minute. Its period is that minute divided by 46,080, which is 32 days. Even periods lie in `marks/even`, odd ones in `marks/odd`. Nobody can try anything more than a period ahead, so whenever the first mark of a new period comes, everything in its table is long over, and the table is emptied. An account thus keeps the marks of about two months, however old it is.

**Who changes a row, and who can guess that it is there:**

| Row | Changes | Can its topic or key be guessed? |
|---|---|---|
| `balances` | Yes: anyone can pay in | **Yes**, by whoever knows a member and an asset |
| `definitions` | Never | By whoever knows the asset |
| `marks` | Never, once there | Of an intention, no, if its id is random. Of a unit, **yes**, if an issuer numbers them |
| `frozen` | Yes: by the asset's freezer | By whoever knows the holder and the asset |
| `rows` | Yes: whoever its terms let take from it | No. An id is a hash over the transaction that laid it |
| of a contract | Yes, by whatever lets its program change it | Often: whoever knows the thing and its program knows what its rows are called. So names in it are random where they are nobody else's business |
| `supply` | Yes: by whoever may make or destroy some | By whoever knows the asset |

**So every `once` id is random** after its first four bytes. The kit makes it so. Where something must be repeatable from another device, its id is made from a secret of the person, never from words alone.

**What "not there" shows.** The proof that a row is missing often ends at the row that stands nearest. It shows that row's *place*, the hash of its key, and a digest of what it holds. In a private ledger the digest is blinded and says nothing. The place is not: whoever can guess the key can hash it and compare. So somebody outside may learn that one other row exists. Which one is chance, as long as the asker has no say in the key.

* **The maker of a proof has to allow it** (`neighbours: true`), or the module answers with the fault `neighbours`. A caller must not set it as a default: for a member's own device it costs nothing, for an answer to a stranger it is a decision.
* **Every step shows neighbours**, since it puts in a mark. So whoever hands out the evidence of a step allows them always.
* **What a private ledger should not answer to strangers:** absence of accounts, balances and units, and which program a contract has: the kit's are known to all. Absence of a deposit in the other ledger's `claims` is what the way out needs, and its name is 32 random bytes that only the parties know.

**No list can be asked of the tree.** It keeps no order but that of the hashes. A device follows the topics it cares for with `changes` and keeps a table of its own (§5).

## 2. The roots

**A topic's root** is the digest at its place in the domain's one tree, under its name. A transaction needs the topics it names and no other, so that is what a host loads, and what a step shows ([Spec 14](14-TOPICS.md)).

**The ledger's root** is that of the map of all topics. It is `domainStateRoot` wherever this ledger says so.

* In a public log it is the digest of that map, the same as if it stood alone.
* In a private one it is the blinded digest. Chronolog's runner blinds and opens the places, so the program never sees a key.

So an answer to another log is one path: topic, row. The root names neither log nor domain. Whoever trusts one knows from elsewhere which ledger it is of.

**What a transition writes** is part of the rules, since in a private ledger the root depends on it (Spec 11 §4, "What counts as written"): each row that differs before and after the whole transition, and no other.

**What a way costs.** The way to a topic takes at most 9,300 bytes in the evidence of a step, and that to a row 9,030 and then the row, for a tree crowded at each of its 256 levels. So nobody can make a step larger by what they keep beside it. How that keeps a step within 512 KiB: [Spec 07 §7.2](07-DISPUTES.md).

## 3. How the tables lie in content nodes

That is Chronolog's alone (`docs/STATE_TREE.md` and `docs/BATCH_PROGRAMS.md` there). The program names paths and never sees a node, and **no root and no outcome depends on how the tree is cut**.

## 4. What a ledger starts from

A binding names a genesis and never a state. `start` makes the first root from it, on every device, so nobody can start a ledger with value nobody issued. The same genesis is right in every log, since it never says which log it is in.

A **genesis** is CBOR with one addition, a **name** in place of a value (below):

```text
{ accounts:  [ { amount, owner, resourceId, unit } ],
  things:    [ { program, config, notice, state: [ { key, value } ] } ],
  resources: [ { issuer, freezer, salt, kind, displayDecimals, maxSupply, mintedBy, metadataDigest } ] }
```

It is the book's, and the rules hand it down. The fields mean what they do in Specs 03 and 04. `config` and `notice` may be null: then the contract has none, and the notice of the book's config. `program` is a program's id, and `value` a CBOR value here and not bytes. What follows from the rest is left out, and the module fills it in, such as an asset's id and origin. Each thing is begun as a topic with its program, and is given that state to start from. This is the one place where a contract's state isn't its own word. The programs are content of the log, so whoever makes the ledger puts them there first.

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

**What cannot stand in a genesis:** a hash over something that has a name in it. Nobody can write it down before the log exists. That concerns a watch, whose terms hold the hash of the other ledger's book, and that names its log. It is opened by a transaction.

`start` is `refused` with the code of the first rule that is broken, or `genesis:malformed`. All devices come to the same.

A genesis has at most 16 MiB. A test starts the same one in many logs, and the kit reads every thing in each.

## 5. How a ledger is configured and read

**The configs** are CBOR, and each holds for as long as its program's binding does. An entry can name the hash of the rules' module and config, so a change of either never turns what somebody signed into something else, where they don't want that ([12-CHANGING-THE-PROGRAM.md](12-CHANGING-THE-PROGRAM.md) §6):

```text
rules: { format: "chronolog-ledger/rules-config/1", maxFuel, noticeMs, home: null | { logId, domainId, source }, book, bookFrom, bookConfig }
book:  { format: "chronolog-ledger/book-config/1", maxFuel, noticeMs, checkable }
```

- `maxFuel` is what an entry may take, at least 1. The rules' is for all layers together, the book's for itself and what is below it.
- `noticeMs` is how long an exchange of a program below is announced beforehand.
- `home` names the ledger whose vaults check this one, and then `checkable` is true: no step may be too large to be shown, and everybody signs the deal itself.
- `book` is the book's module and `bookConfig` its config, as bytes. `bookFrom` says from when on another book holds, and is null as long as there was only one.

None says anything about the log this ledger is in, its members or their roles, or what to believe of other ledgers: that is up to whoever relies on it ([Spec 06 §1](06-COMPOSITION-AND-MINIMAL-CORE.md)).

**A payload** is what [Spec 03 §2.1](03-RESOURCES-AND-AUTHORITY.md) says, and is offered as `ledger/transaction/1`.

**Each layer is asked for its own,** with a list of questions, and answers with a list of the same length, so a screen is one call to each. Each is about the root that the host chose. `null` means there is none.

**`ledger/book/1`,** of the book:

| `kind` | Asked by | Answer |
|---|---|---|
| `balance` | `owner`, `resourceId` | an amount, 0 without a row. A unit is asked for as the asset it is (Spec 03 §1.2) |
| `row` | `rowId` | the row, as long as something is left in it |
| `state` | `thing`, `rowKey` | a row of a contract, as bytes |
| `resource` | `resourceId` | `{ definition, supply }` |
| `mark` | `topic`, `mark` | `{ mark, known }`: the mark, or null. `known` is false when marks of its time have made place for later ones: then nobody can tell from the state whether it was carried out |
| `limits` | | `maxFuel`, `noticeMs`, and the book's own bounds by name |

**`ledger/rules/1`,** of the rules: `frozen` with `owner` and `resourceId`, since when and why somebody is frozen in an asset, or null (a unit is asked for as the asset it is); and `limits`, that is `maxFuel`, `noticeMs`, whether the ledger is `checkable`, and which `book` it has.

**`ledger/contract/1`,** of each contract: a list of keys, answered with the rows. Which program it has, Chronolog says.

An unknown `kind` is the fault `interface`.

**`ledger/rows/1`** is what `changes` answers in, on every layer. A row's `value` is the CBOR of `{ key, row }`: `key` is the id in the topic's name, and then the row's key there if it has one (`[owner, resourceId]` for a balance), and `row` the record. A contract gives its key and its row as they are. It is filed under these labels, each with a list of 32-byte values:

| Label | Which rows | Value |
|---|---|---|
| `owner` | balances, laid rows, freezes | who has it |
| `asset` | balances, laid rows, definitions, supplies, marks of units, freezes | the assets it is of |
| `price` | laid rows | what the owner is paid in |
| `named` | contracts' rows, laid rows | every 32-byte string in the value; whom the terms name |

`named` finds what concerns a person or a thing, for any program, also one that nobody here knows. It may find too much, and whoever reads the terms sees that.

## 6. Showing a row, and showing a step

**A row** is shown by a witness of the tree for its path. Whoever holds the root reads the row, or that there is none, or that the witness does not show it.

**A step** is shown by the witness of all that it read, what the book was asked and given, and in a private ledger the keys of its one edit (Spec 11, `judge`). Whoever holds the root before it runs the book on that, with the contracts it asks, and gets the outcome and the root after it. Nothing else is needed but its time ([Spec 07 §3](07-DISPUTES.md)).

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
| A domain id of 256 characters is read and one of 257 is not, in every place | Vectors |
