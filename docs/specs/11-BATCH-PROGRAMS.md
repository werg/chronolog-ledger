# Batch programs: an interface for Chronolog

Status: proposal of 2026-12-23, reviewed. The host is being built from it (`packages/materializer/src/batch-program.ts` in Chronolog), and the messages in §2 are meant to stay as they are. It is meant to become `docs/BATCH_PROGRAMS.md` in Chronolog. The module is not built yet. The numbers come from a
throwaway module with the ledger's real rules (`crates/ledger`) and the state tree (`rust/core/tree`).

A batch program is a WebAssembly module that takes several facts at once, as bytes, on a state it knows only by its root. The ledger is the first one. It
replaces the JSON reducer call of `wasm-pure` packages (§8).

## 1. The idea

- **The state is a root.** 32 bytes, the root of a state tree (`STATE_TREE.md`) that the topic holds. What is below the root lies in ordinary content nodes.
- **The module is a function.** The same root and the same facts give the same outcomes and the same new root. It has no imports: no clock, no
  randomness, no store, no way to ask in the middle.
- **It says what it lacks.** Instead of an answer it may return a list of what it needs: nodes, and signatures to check. The host gets
  them, all at once, and goes on with the call.
- **It knows nothing of the log's authority**, neither roles nor members. Who may do what in the program's state stands in that state. So the same root and the same facts are really all there is, and nobody gets a power over a ledger by administering its log.
- **The host does what is slow or its own**: reading and writing nodes, checking signatures natively and once.

So a fold, a pending view, a branch or a judge holds a root, and beside it the content hash of the top node, by which the host finds it (§3). Copying a state costs
64 bytes.

A state is public or private (`STATE_TREE.md` §8.6). A private one is blinded with keys that only its readers have. Without them nobody can tell from a digest whether a guess at a value is right.
Its key changes when a member leaves, and each place stays under the key it was last written with. So a private state has several keys, each with a number that only goes up.

## 2. The module

It is built for `wasm32-unknown-unknown` without SIMD and with a maximum memory, as Chronolog's sandbox asks today, and has three exports:

| Export | |
|---|---|
| `memory` | |
| `alloc(length) → pointer` | Where the host writes the next message |
| `call(pointer, length) → pointer << 32 \| length` | One message in, one message out |

Messages are canonical CBOR: maps with texts as keys. `kind` names the message, and the other fields are those below. **Bytes are byte strings, never hex**, and digests have 32 of them. A field that does
not apply is left out. A message with a field that is not listed here, or in the wrong place, is a `fault`.

These fields come up again and again:

| Field | |
|---|---|
| `config` | Bytes, as the binding has them. Only the program knows what they say. They say nothing about the log or its members |
| `place` | `{ log, domain, creator, module }`: the log's id, the domain's id as text, the public key that made the log, and the module's own content hash, which it cannot compute. The host says this and not the binding, so a binding can't lie about it, and can be the same in many logs. In a `judge` it is the place the step was made in |
| `root` | The state's root |
| `keys` | For a private state, and only for one: a list of `{ number, secret, inside }`, rising by number, from 1 to 2^32 − 1. They are the two keys of the place where the topic stands in the domain's tree (32 bytes each), one entry for each number the state has been written under. An entry above `stateKey` is not used |
| `stateKey` | With `keys`: the number under which this call writes. The batch's header names it. The module takes it as given |
| `fact` | `{ id, request, author, atMs, payload }`. `id` has 32 bytes. `atMs` is the time that counts, and the program never hears of another: on a batch lane the one `now` of the batch, in timestamp order the fact's own time. Whatever runs out is compared with it, or an old date would bring back what has run out. `request` is the 32-byte hash by which Chronolog names the request (log, topic, partition, author and command id, or the intent id without one): what the ids of its effects are made from. `author` is the public key that signed the fact, and is left out if nobody did; in a private domain it is the author inside. The ledger lets that signature count for what the fact holds (Spec 03 §2.1). `payload` is the bytes as they were signed |

An instance works for one `place` and one set of keys, and is thrown away with them. The module puts a key in no answer, but for the keys of a single edit where they were asked for (`evidence`).

### What the host sends

| Message | Fields | It ends with |
|---|---|---|
| `about` | None | `about` |
| `bound` | `config`, `payloads` | `bounds` |
| `start` | `config`, `place`, `genesis` (bytes), `keys`, `stateKey` | `done`, or `refused` |
| `run` | `config`, `place`, `root`, `keys`, `stateKey`, `sinceMs`, `facts`, `trace`, `neighbours`. `sinceMs` is the `atMs` of the fact before the first one of this run, whatever its outcome (accepted, refused or `program:work_limit`), and 0 if there was none | `done` |
| `judge` | `config`, `place`, `root`, `fact`, `evidence`, `editKeys`, `committed` (§4) | `verdict` |
| `query` | `config`, `place`, `root`, `keys`, `interface` (text), `ask` (bytes) | `answer` |
| `changes` | `config`, `place`, `from` (a root, or left out for an empty state), `to`, `keys`, `interface` | `rows`, several times |
| `adopt` | `from` (the hash of the module before), `was` (the config before), `config`, `place`, `root`, `keys`, `stateKey` | `done`, or `refused` |
| `more` | The answers to the last `needs`, in its order | |
| `next` | None. Judge the next fact, or give the next part | |

`more` and `next` go on with a call; the others begin one. A message that begins a call drops the one that was open. `trace` is `none`, `roots` or `evidence`.

### What the module answers

| Answer | Fields |
|---|---|
| `about` | `interfaces`: what `query` and `changes` can be asked by, with version, such as `ledger/read/1`, `ledger/rows/1`, `ledger/transaction/1`. `adopts`: list of `{ module, how }`, with `how` `same` or `converts`. `guard`: the instructions for each unit of fuel (§5) |
| `bounds` | `fuel`: for each payload the most it can count (§5), whatever its bytes are |
| `needs` | `nodes`, `signatures`, `judges`, each a list. See below |
| `ready` | None. Everything the next fact is known to need is there |
| `judged` | `code`, `stage`, `fuel`, `answer`. The outcome of one fact |
| `done` | `root`, `nodes` (new ones), and with `trace` a list of one entry for each fact |
| `verdict` | `says`, and with `outcome` also `code`, `stage`, `fuel`, `root` (§4) |
| `answer` | `bytes` |
| `rows` | `rows`, and `last`: whether these were the last. `emptied` lists tables in which everything went at once, before the rows of this answer; those rows are not listed one by one. Otherwise `next` asks for more |
| `refused` | `code`. The program does not take this genesis or this state. Every device comes to the same |
| `fault` | `code`, and with `key` a `digest`. Nothing was decided and nobody may record it as an outcome. `time` says that a fact's `atMs` is before that of the fact ahead of it, or before `sinceMs`: the host's order is wrong. It is no refusal of the fact, since whoever is shown that step alone could not come to the same |

**An outcome** has `accepted` or a refusal as `code`, the `stage` at which it was decided, the `fuel` the program counted (§5), and an `answer` to the author as bytes.

**`needs`** has:

- `nodes`: `{ digest, from, at, wrong }`. The node is link number `at` (from 0) of the node with digest `from`, which the host has handed over or taken from this instance before. For the top node both are left out. `wrong` is there, and true, if the bytes
  the host gave for it last time were not that node. At most 1,024 at once.
- `signatures`: `{ key, message, signature }`. ML-DSA-65; the answer is true or false.
- `judges`: `{ module, message }`. The `judge` message for another module, whose hash is `module`, as bytes. The answer is the bytes of its `verdict`, or null if it gave none under its guard
  ([12-CHANGING-THE-PROGRAM.md](12-CHANGING-THE-PROGRAM.md) §8). A module that is itself asked by `judges` gets no such answer.

`more` has the same three lists with the answers, and a list with nothing in it is left out in both. A node's answer is its bytes. All are answered at once: a host that does not have a node waits, or drops the call.

**How the messages follow each other in a `run`.** Loading and judging are kept apart, because only judging counts for the guard (§5):

```text
run  → needs | ready
more → needs | ready            takes the nodes in and says what is still missing
next → judged                   judged exactly one fact
     | needs                    a row led to one that is not there; the attempt is given up and does not count
     | done                     after the last fact: changes the tree once for all of them
```

`judge` goes the same way with one fact, and gives `verdict` in place of `judged` and `done`. `start`, `query`, `changes` and `adopt` have `needs` and `more`, and no `ready`.

| `trace` | For each fact |
|---|---|
| `roots` | `root`: the root after it. In a private state also `editKeys`: the hash of its edit's keys. This is what somebody who signs steps commits to |
| `evidence` | Also `witness`: all that was read, and in a private state `keys`: those of this one edit. That is what a judge gets. Only for a step somebody asks about |

The keys of an edit open the places that the edit goes through and sets, and no others. Their bytes are those of `EditKeys` (`STATE_TREE.md` §8.8), here and as `editKeys` of a `judge`. The state's own keys never leave the devices of those who may read it.
A witness in a private state may show the places of neighbouring rows, which are hashes of their keys. The tree makes such a witness only if it is told that it may, with `neighbours: true`; without it
the answer is the fault `neighbours`, and the signer learns that before handing anything out.

**Faults:** `message` (the host sent something it may not), `config` (no config of this program), `state` (tables that no version of it wrote), `interface` (not offered), `neighbours`, `memory`, and `key`: none of the `keys` opens the place with this
digest, so this device lacks a key or has a wrong one. After a fault the call is over, and the state is as it was.

**`changes`** gives each row that differs between two roots, in the words of an interface: `{ table, key, value, labels }`. `value` is left out if the row is gone. `labels` has a list of byte strings for each name under
which the row is filed, such as `owner` or `asset`. So a device can keep a table of its own and look things up in it, without knowing how the program lays out its rows.

**`adopt`** is asked only if `about` says `converts`. With `same` the root before is the root to go on from, and a module that is not in the list is not taken over ([12-CHANGING-THE-PROGRAM.md](12-CHANGING-THE-PROGRAM.md) §5).

### How nodes are named

**The module never sees or computes a content hash.** It names a node by the digest of its top in the tree. A node's bytes hold the tree digests of the nodes
below it, and its content links are those nodes' content hashes, in the same order. So the module asks for "link 3 of that node", and the host finds it without reading a node itself. It keeps, for as long as the
instance lives, which content node each digest was that it handed over or took.

New nodes come as `{ digest, bytes, links }`, the lower ones first. Each link is `{ new }`, the number of an earlier node in the same list, or `{ from, at }` as in `needs`, for a node that stays as it was. The host fills in the content hashes and
hashes each node once. The last one is the top. If nothing changed the list is empty.

Hashing 4 KB with SHA-256 in the module would cost more than checking the node does.

## 3. State in content nodes

The largest parts of a tree that fit into 4 KB are a node each. The parts above them are cut the same way, with 64 bytes for each node below. The
cut follows from the content alone, so all devices that write by this rule write the same nodes.

- They are ordinary content nodes with ordinary links. So sync, deleting what no kept root reaches, checkpoints and encryption work as they do now, without a
  new kind of address. (`STATE_TREE.md` §3 proposes the kind `cas:tree1-…`; this makes it unnecessary.)
- **No root and no outcome depends on the cut.** A node from somebody else may be cut in another way and still have the right digests. The module takes it, and it stays
  as it is until something in it changes. So the content hash of a node must never be in anything that several devices sign or compare: only the root. Nor may fuel depend on it. A node of
  more than 8 KB counts as missing, and the guard for loading (§5) reckons with the worst cut, one level a node. A test cuts a state at random and compares outcomes and roots.
- **The top node is found by its content hash**, which the root does not say. The host keeps both. For a root that somebody else signed, the hash comes from outside and is only a hint: the module
  checks the node against the root. If the hash is wrong, the node is *missing*, and the host asks elsewhere. That is never a refusal.
- In a private state a node has the plain rows, as today's nodes do, the blinded digest of each node below, and for each place the number of the key it was written with. The number is in no digest. So a node with a wrong
  number gives other digests than the node above names, and counts as *missing* like any other wrong node, never as a refusal. The secrets are not in it, since the module makes them from the key. The
  host encrypts it like other content of a private domain. Changing a private state takes the tree about a third longer.
- The module checks a node when it loads it: its rows must give the tree digest that the node above names. The host's check of the content hash is not
  enough, since whoever wrote the node could have lied about the digest.
- A row in a node has its key and not only the hash of it. Otherwise nobody could list a table.

**What is written**, on a ledger with 20,000 accounts that 20,000 payments have gone through (60,002 rows). A payment changes two balances and adds a receipt
and a request. Counted, not estimated; the bytes include 64 for each link.

| | One payment | 256 payments | The whole state |
|---|---|---|---|
| Today (prolly tables) | 15 nodes, 109 KB | 980 nodes, 6.07 MB if written once; 3,194 nodes, 25.7 MB as it is, once a payment | 1,829 nodes, 10.4 MB |
| Nodes of 1 KB | 19, 11.9 KB | 1,760, 1.29 MB | 11,364, 7.9 MB |
| Nodes of 2 KB | 15, 17.8 KB | 1,171, 1.68 MB | 5,541, 7.5 MB |
| **Nodes of 4 KB** | **12, 29.6 KB** | **887, 2.50 MB** | **2,724, 7.3 MB** |
| Nodes of 8 KB | 8, 44.4 KB | 709, 3.72 MB | 1,420, 7.2 MB |
| Nodes of 16 KB | 8, 77.1 KB | 530, 5.25 MB | 728, 7.2 MB |

4 KB is the smallest size that writes fewer nodes *and* fewer bytes than today in every case. Smaller nodes would be faster to load (§6) and write fewer bytes, but
more objects.

## 4. What the host does

### One batch

1. Take facts of the topic in log order. Close the batch before a fact that also writes another topic, before a change of the binding or of `stateKey`, and where somebody
   signs a root. At most 2 MB, 1,024 facts, or a sum of fuel (§5). Where a committee orders, its header closes the batch: `stateBefore` in Chronolog 0.4.0 is the root before each
   batch, and `stateKey` beside it the number of the key that this batch writes with, 0 for a public state. Its format name must then be the state tree's, one for public and one for private states. Elsewhere nobody signs roots between checkpoints, so the host cuts as it likes and only a
   checkpoint closes a batch.
2. `run`. The usual answer is `needs`, with everything the facts name: the module reads all payloads first and collects before it judges.
3. Read the nodes side by side and check the signatures natively. Then `more` until it says `ready`, and `next` for each fact.
4. Again while there are needs. On a warm instance (below) one round is normal. On a cold one it is one for each level of nodes, 3 at 20,000 accounts, and one more where a row
   leads to another, such as a purchase's rules to a permission.
5. `done`: the tree was changed once for the whole batch. Keep the root, the outcomes and the new nodes.

**How the facts are cut into batches changes nothing,** as long as they write under the same `stateKey`, whose changes are fixed by the headers. Two batches after each other give the outcomes and the root of one. Each host may cut as it likes, and a test
does it at random.

**A checked signature stays checked.** The host remembers (key, message, signature) by hash, so folding again checks none twice. Only the host's native code does it,
because it is much slower in WebAssembly.

**A fact that also writes another topic is a batch of one.** If another part of it is refused, the host drops the new root and its nodes. Nothing has to be undone.

### An instance is only a cache

The host may keep an instance between calls. It then has the nodes it has read, under their digests, and needs only what is new. It must give the same
answers as a fresh one, and the host may throw it away at any time. A test runs each batch on both. The module drops its nodes by itself above a limit.

### The device's own pending writes

What the person sees is the settled state with this device's unsettled writes on top. That is one more call:

    settled = S,  pending = [p1, p2]         view = run(S, [p1, p2])
    a batch b settles:  T = run(S, b)        view = run(T, [what is still pending])

- The view is a root like any other. Its nodes stay in memory and are never stored, so throwing it away is forgetting a root and a few nodes.
- Making it again costs a run of the pending facts, about 0.3 ms for the first and 0.15 ms for each further one, and no new signature checks. With 20 pending
  payments that is about 3 ms for each batch that settles.
- A pending fact that the new state refuses gets its refusal here, before it settles. The person can be told at once.
- `trial()` (would this be accepted?) is a run whose answer is not kept.
- The engine's `ahead` copy becomes unnecessary for such a topic. So do the parallel runs: within a batch the module goes in order.

### History that changes behind a settled base

A late fact or a merged branch can put a fact before others that were already folded, and a change of authority can take one away.

- The host keeps the root after each batch for as long as the history before it may still change. That is 64 bytes a batch, and the nodes that only it needs: at most what
  the batch after it replaced, 2.5 MB for 256 payments spread over 20,000 accounts.
- It starts at the last root before the change and runs what follows again: 1,000 payments take about 0.15 to 0.25 s, 100 about 25 ms. The signatures were checked.
- The host may stop early at a fact where the root is the one the old history had there, if the facts after it are the same, in the same batches of `stateKey`. Nothing else goes into an outcome.
- When a base can no longer change, its root is dropped, and the store deletes what no kept root reaches. That works by links, as for other content.
- A change of the authority that lets in and keeps out the same facts runs nothing again.

The base can be the root of any checkpoint too: a device that opens a log starts from a signed root and loads nodes when they are asked for.

### What counts as written

In a private state the root also depends on which places were written, since a place that is written comes under the current key and all others stay under theirs (`STATE_TREE.md` §8.6). So this is part of the rules, and every implementation does the same:

- **A table can be emptied in one write**, whatever it holds: the edit sets its place to an empty map, or to one with only the rows put in since. The root is the same as if each row had been taken out. A table that is empty already is not emptied again, since under a new state key that would give another root.
- **What a transaction leaves as it found it, it does not write.** That is judged by the row before the whole transaction and the row after it, and not by what the rules did in between. A payment from an account to itself does not write its balance.
- **What a transaction changes is written,** also if a later one of the same batch changes it back. The batch then sets the row to what it was.
- **A row that one transaction puts in and a later one takes out is taken away** by the batch, though it was not there before.
- **A refused transaction writes what its refusal leaves behind,** and nothing if it leaves nothing.

So a batch makes one edit of all rows that any of its transactions wrote, each with its last value. That gives the same root as one edit for each transaction, and so the cut into batches still changes nothing. In a public state none of this can be seen.
A test runs the same transactions one by one, in one batch and cut at random, with a new key between the two halves, and with rows that go back, come and go. The roots are the same.

### A judge

Somebody who checks a disputed step calls `judge`: the root before, one fact, and the evidence. Evidence is the tree's own witness form, one path for each row, not whole nodes: 2.9 KB for a payment
instead of 12 KB. A missing node is no question then but the answer "this evidence does not show it".

The `verdict` says one of four things: `none`, this is no evidence for this step; `short`, it shows too little; `keys`, the signer committed to keys that do not fit; or `outcome`, with what the fact comes to and the root after it. The host
compares that with what was claimed.

In a private state the evidence has the keys of this one edit (`editKeys`), and `committed` is the hash of them that the signer put into the step. The judge goes in this order:

1. Is the hash of the keys the one the signer committed to with the step? If not, the evidence is no evidence (`none`), and says nothing about the signer.
2. Do the keys cover the edit (`covered`)? The answers are three. *Missing* is `short`. *No* is `keys`: the signer committed to keys that do not fit, and that is the signer's fault, like a wrong step.
3. Only then the edit is made and its root compared. A wrong key for a new place gives another root and no error, so without 1 and 2 the judge could not tell a wrong rule from a wrong key.

**`judge` goes from bytes to bytes:** root, witness, keys and transaction go in, and the verdict comes out. Its call reads no clock and nothing else from outside, but it can ask about signatures and other modules' verdicts. **Each such question, with the
answer the module was given, is part of what the verdict says**, as `{ key, message, signature }` with true or false, and as `{ module, message }` with the verdict's bytes or null. Whoever relies on a verdict has to have checked each answer, or have it shown
as well, and accepts nothing before that. No answer is ever a silent assumption. A question for nodes cannot come up here: what the witness lacks is `short`.

The judge learns what the witness and these keys open: the rows of this one transaction. It never gets the state's own keys. It is not told the number of the key either, since it could check nothing with it: which key a
place was written under shows in the secrets the signer committed to. A signer who used an old one changes no outcome by it, only what a former member can still test, and the members do not sign that root, since theirs is another.

### Queries and lists

`query` reads by key and works like `run`. No rule can list a table. For lists that people see, such as their objects, a device keeps a table of its own and follows the state with `changes`, which compares two
roots and goes down only where they differ. The rows themselves come out, not whole nodes.

## 5. Fuel, and transactions made to be slow

**An outcome has the fuel that the program's own rules count, and never the meter's.** The meter cannot be in it: the same 256 payments on the same root took 205,518,437, 206,046,084 and
205,306,907 units, depending only on which nodes came along and what lay where in memory. And a formal model can say something about the rules' count, and nothing about a compiler's.

But a program that only counts part of its work can be made to stand still by whoever finds the rest. So there are four parts:

**1. The rules count all work whose size the sender chooses.** For the ledger: the steps of predicates, and a fixed price for each byte that is decoded and hashed, which covers
signatures, statements and imports, for each row that is read or written, and for each predicate the size of what it is shown. All of it but the predicates' steps follows from the transaction
alone. So it is counted before anything is read, and a transaction over the limit is refused by the rules. The prices belong to the rules: they are in the spec, in Lean and in every implementation.

**2. The guard is set from the worst case.** Work by the meter divided by the rules' count is measured over transactions made to be bad. The guard for one transaction is at least four times the worst
found. For the ledger the worst takes 435 instructions of the metered module for each unit counted, so the guard is **2,000 a unit**, 4.6 times that. A test (`conformance/work.test.ts`) makes all
of these again (`bad-transactions.ts`), each in company under the guard and alone under twice the guard. The checks of signatures are the host's and not in it.

| What was made to be slow | Instructions a unit |
|---|---:|
| Predicates: products and quotients of 256 bits | 387 to 435 |
| Predicates: long lists and large values made | 354 to 384 |
| Predicates: hashes, of short and of long texts | 310 to 321 |
| Programs added, or run for each of 32 outputs: many types, deep types, literals, booleans, records | 98 to 300 |
| A mebibyte of evidence: a step shown, one too many, one wrong at its last byte | 35 to 268 |
| 32 full objects moved, with 32 more read | 198 to 242 |
| Datums that name their own outputs | 97 to 226 |
| Predicates: variables, lists read, records read, large values compared | 25 to 219 |
| A mebibyte of statements | 115 |
| Definitions, capabilities, units minted | 33 to 102 |
| Imports with the largest committees | 45 to 47 |
| 64 accounts, each paid into again and again | 30 |
| `bound` itself, at worst | 40 |
| **Everyday transactions, for comparison** | **42 to 62** |

No transaction made memory grow by more than 1 MB. The guard for it is 16 MiB.

**3. Hitting the guard does not stop a device.** The transaction is run again alone: on a fresh instance, on the root before it, with exactly the nodes it asks for, and with twice the guard. If that ends, its
outcome counts. If not, the outcome is a refusal by name, `program:work_limit`, and the state stays as it was. The host gives this refusal, not the module, and leaves the fact out of the batch. The root before it is not at hand in the
middle of a batch, and the instance is lost. So the host ends the batch before that fact, runs the fact alone, and goes on with the rest.

The guard for one fact is `guard` from `about`, times what `bound` said for it. Because a module can name any number there, the host has a greatest guard of its own for a fact, which is pinned like the cost schedule (below).

**4. Memory in the same way.** An instance starts afresh before it can run full. A transaction that needs more than twice the usual limit alone is refused by the same name.

A real failure of the device, such as no memory to be had below that limit or an error in the engine, is a stop. Nothing else is.

### When all devices agree on this

A device that never hits the guard and one that does must come to the same outcome. That holds under one condition: **whatever passes under the guard in company passes under twice the guard alone.**
Three things in the interface are there only for that:

- **The meter is read for each transaction, not for a batch.** With one allowance for a whole batch, a dear transaction could use what cheap ones left over. It would pass on one device,
  and be refused on another that cut its batches differently. So after each fact the module hands control back (`next`), and the host sets the meter anew. That is one call more for each fact, and no copying.
- **Loading nodes and changing the tree are not in that count.** In company the nodes are there already, and the tree is changed once for all. Alone, a transaction pays for both. The difference can be more
  than a factor of two: a payment took 1.3 million units with its nodes at hand and 3.1 million without. So only judging counts for the guard: decoding a transaction and running the rules
  on rows that are there. If a row is missing the attempt is given up and does not count.
- **The cost schedule of the meter is pinned with the log**, like the module. Otherwise two versions of Chronolog would draw the line at different places.

What is left to differ is where the allocator puts things and whether a row comes from the tree or from an earlier transaction of the batch: 0.4 % in the runs above. Twice is ample. A test runs every bad
transaction in company and alone and compares.

*Loading and changing* have a guard of their own. Their work is linear in what they are given: the bytes of the nodes, and the levels of the tree for each row. It is a guard against a fault in the module, and
hitting it stops the device. This is the one place where the meter does that, so no transaction may ever reach it. That holds under two conditions:

- The host sets it from a bound for the greatest crowding there can be, **256 levels for each row**, and never from the levels it happens to see. Anybody can crowd a place with keys made for it.
- The rules price **every row a transaction names, before anything is loaded**: also rows that turn out not to be there, and rows of a transaction that is refused later. Otherwise asking would be free.

A test crowds a place on purpose, with a tree whose places can be chosen, and reads, writes and removes there.

**What a refusal by the meter costs elsewhere.** `program:work_limit` is the only outcome that Lean and a proof cannot check, since it is about a compiled module. A judge has to run
the transaction alone with the meter, as in 3. It changes no state. A proof of a batch leaves such a transaction out and proves nothing about it. A signer who claims it wrongly has left a transaction out, and
re-running shows that.

### All transactions together

The limits so far are for one transaction. They do not keep one sender from filling a batch with 1,024 transactions that each take the most they may.
With 10 million units each, at the worst ratio measured, one such batch would take every replica more than half an hour.

So **whoever orders bounds the sum of fuel, for each batch and for each author in it.** This is something Chronolog has to offer:

- **The module says what each transaction can count at most (`bound`)**, before anything is judged or even checked. In a ledger that is its count, which follows from its bytes, and the limits it names for its predicates.
  Nothing may ever count more than `bound` said, or the sum bounds nothing: the ledger proves that (`bound_holds`), and its tests check it on every transaction they make. It is asked about anything somebody sends. So it answers for
  bytes that are no transaction too, with the price of refusing them, and it is in the table of bad transactions itself: a unit of its answer takes no more than one of judging. A payload whose bytes alone cost more than the ledger allows is not decoded.
- The sequence policy of a domain names two numbers: fuel for each batch, and fuel for each author in a batch. The one who orders leaves out what goes over, and it waits for a later batch. Members who check a proposed batch
  refuse one that goes over the first number. Whether one author got too much is the business of whoever orders.
- **It decides when something gets in.** The program's rules know nothing of it, and neither does Lean. But waiting is not harmless: a fact that is kept out for longer than the domain's `windowMs`, ten minutes as a rule, comes in as `late`, and
  such a payment does not happen. So whoever fills the batches can stop others that way. The bound for each author is there against that, and a price where the ledger is open. A payer whose payment came too late signs again.
- Where nobody orders, a device can only bound its own work: it folds in slices, so that a flood makes it late and does not freeze it.

**An open ledger needs a price beyond that.** Where anybody can make new keys for nothing, a bound for each author bounds nobody, and the bound for each batch then lets a flood crowd out everybody else. Such a ledger must charge
for the fuel that a transaction declares, before it is judged, from an account that has it. That comes with the new form of a transaction. Without a price a ledger should let only those write whom it knows.

If part 1 is right, the guard is never hit. It is there so that a mistake in the prices costs one transaction and not the ledger.

## 6. Measured

Intel i7-1360P laptop, Node 24, one thread, load 24 to 36 from other work. Medians of two to four rounds, the fastest run in brackets. Payments between different people on
the ledger above. Signature checks and content hashes are the host's and not included.

| In µs, for each payment | Alone | In a batch of 16 | In a batch of 256 |
|---|---|---|---|
| Native | 99 to 117 (61) | 83 to 99 (63) | 82 to 91 (71) |
| WebAssembly | 192 to 226 (90) | 136 to 156 (118) | 113 to 148 (71) |
| **WebAssembly, metered** | **247 to 280 (168)** | **142 to 192 (123)** | **145 to 174 (123)** |
| WebAssembly with SIMD, not metered | 178 to 201 (95) | 118 to 144 (71) | 111 to 134 (104) |
| Metered, and every node of 4 KB loaded for the first time | 377 (235) | 320 (258) | 251 (203) |
| The same with nodes of 2 KB | 285 (219) | 237 (217) | 176 (127) |

- **Metering costs about a quarter.** Single rounds gave 2 to 46 %; the machine's load moves it.
- **Without SIMD the tree takes 20 to 32 % longer, and a whole payment 1 to 17 %.** That is worth neither new rules in the sandbox nor a native path. If the rules
  get much cheaper, as with numbered accounts, it should be measured again.
- Two thirds of the time are the rules. The rest is opening the paths and changing the tree.
- **Loading nodes is the largest part of a cold batch**, since all rows of a node are hashed to check it. A warm instance does not pay it again.
- In the rows with loaded nodes, a row came with the hash of its key instead of the key. Hashing the keys comes on top: one more hash of two blocks for each row.

## 7. A genesis

`start` takes it as bytes, so the hex goes and with it half of the size.

| | Rows it can hold |
|---|---|
| Today: JSON with hex, in the fact that binds the program | Just under 1 MiB |
| As bytes in that fact | Just under 1.5 MiB: Chronolog takes facts up to 2 MiB as they are sent, and bytes are sent as base64 |
| As a content node that the binding names | 16 MiB, the ledger's own limit for decoding |

The third needs nothing new, as large data is meant to go into content. Nothing more is planned for larger ones.

## 8. What goes away

- **In Chronolog:** the ledger's use of `chronolog:prolly` and `chronolog:crypto` in a reducer, and the JSON reducer call of `wasm-pure` packages (`WasmSandbox.invokeReducer`, `chronolog-wasm/v1`).
- **In the ledger:** the TypeScript kernel and reducer, the sandbox shims, the second evaluator, the interpreter's own module, and the prolly tables with their Lean model.

What that JSON call can do, and what does it afterwards:

| Today | Then |
|---|---|
| `reduce`, with state and payload as JSON | `run` |
| `query` | `query`, by a named interface |
| `describe` (what an operation does, in words) | `query`, by an interface of the program's own |
| `onConflict` (what to do when an operation lost against another) | Nothing: in a batch the order is fixed, and the later fact is judged on what the earlier one left. Its `answer` tells the author |
| `config`, `logId`, author, time, operation id | `config`, `place` and `fact` |
| Imports `sha256`, `cas_get`, `cas_put` | The module brings its hash; its nodes come by `needs` and go by `done` |
| The state of other topics (`topics`) | **Not in a batch program.** It would have to run again whenever such a topic changes. A reducer in JavaScript has it |
| `tx.importedFrom`: where an operation taken over from another log came from | **Not in a batch program.** The same |

A reducer in JavaScript that imports a package in WebAssembly stays, and with it everything the last two rows need. Only Chronolog's own tests have a package that is called as a reducer directly.

## 9. Open questions for review

None at the moment. Being built elsewhere: the two bounds on fuel (§5) in the domain's sequence policy, and a price for the fuel a transaction declares, with the new form of a transaction.

Answered in the review:

- `query` is enough for effects, and a program needs no results kept by the topic. The committee's header closes a batch where there is one (§4).
- A batch program has a budget of its own, in the units its rules count, and not `factFuel`, which counts QuickJS steps. A fact that also writes another topic has both. No outcome records what the meter counted.
- A command's input may be bytes. Programs that take JSON refuse it by name. So a payment's 6.1 KB travel as 8.2 KB instead of 12.3 KB.
- A checkpoint has the state's number of the key beside its root, and a wrong one is refused by name.
