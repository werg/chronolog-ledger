# Batch programs: an interface for Chronolog

Status: proposal of 2026-12-23, for review. It is meant to become `docs/BATCH_PROGRAMS.md` in Chronolog. Nothing here is built. The numbers come from a
throwaway module with the ledger's real rules (`crates/ledger`) and the state tree (`rust/core/tree`).

A batch program is a WebAssembly module that takes several facts at once, as bytes, on a state it knows only by its root. The ledger is the first one. It
is meant to replace the JSON reducer call of `wasm-pure` packages (§8).

## 1. The idea

- **The state is a root.** 32 bytes, the root of a state tree (`STATE_TREE.md`) that the topic holds. What is below the root lies in ordinary content nodes.
- **The module is a function.** The same root and the same facts give the same outcomes and the same new root. It has no imports: no clock, no
  randomness, no store, no way to ask in the middle.
- **It says what it lacks.** Instead of an answer it may return a list of what it needs: nodes, signatures to check, questions about roles. The host gets
  them, all at once, and goes on with the call.
- **The host does what is slow or its own**: reading and writing nodes, checking signatures natively and once, knowing who has which role.

So a fold, a pending view, a branch or a judge holds a root, and beside it the content hash of the top node, by which the host finds it (§3). Copying a state costs
64 bytes.

A state is public or private (`STATE_TREE.md` §8.6). A private one has a key of its own. Without it nobody can tell from a digest whether a guess at a value is right.

## 2. The module

It is built for `wasm32-unknown-unknown` without SIMD and with a maximum memory, as Chronolog's sandbox asks today, and has three exports:

| Export | |
|---|---|
| `memory` | |
| `alloc(length) → pointer` | Where the host writes the next message |
| `call(pointer, length) → pointer << 32 \| length` | One message in, one message out |

Messages are canonical CBOR with texts as keys.

### What the host sends

| Message | Fields |
|---|---|
| `bound` | `payloads`. Answers with the most fuel each may count (§5). Needs no state and no key |
| `start` | `config`, `genesis` (bytes), `key`. Answers with the first root |
| `run` | `config`, `root`, `facts`, `key`, `trace` |
| `judge` | `config`, `root`, one `fact`, `evidence`, `keys` (§4). Never answers with `needs` for nodes |
| `query` | `config`, `root`, `ask` (bytes), `key`. Answers with bytes |
| `changes` | `from` (a root, or none), `to`, `key`. Answers with every row that differs, in parts |
| `more` | The answers to the last `needs`, in its order |
| `next` | Nothing. Go on with the next fact (§5) |

`key` is the state's 32-byte key, and is absent for a public state. An instance works with one key only and is thrown away with it. The module puts the key in no answer.

A fact is `{ id, request, author, atMs, payload }`. `payload` is the bytes as they were signed. `request` is the signed command id, or the intent id without one, as today.

### What the module answers

| Answer | Fields |
|---|---|
| `needs` | `nodes`: tree digests. `signatures`: key, message, signature. `asks`: fact, and a question to the log's authority as of that fact's place, such as "has this key the role R" |
| `done` | `root`, `nodes` (new ones), and with `trace` one entry for each fact, below |

| `trace` | For each fact |
|---|---|
| `roots` | The root after it. In a private state also the hash of its edit's keys (`edit-keys`). This is what somebody who signs steps commits to |
| `evidence` | Also the witness of all that was read, and in a private state the keys of this one edit: what a judge gets. Only for a step somebody asks about |

The keys of an edit open the places that the edit goes through and sets, and no others. The state key never leaves the devices of those who may read the state.
A witness in a private state may show the places of neighbouring rows, which are hashes of their keys. The tree makes such a witness only if it is told that it may. So `trace: evidence`
has a field `neighbours`; without it the answer is an error by name, and the signer learns that before handing anything out.

Between two facts of a `run` the module answers `judged`, with that fact's outcome, and waits for `next`.

An outcome is `accepted`, or a refusal with code and stage. Both have the fuel the program counted (§5) and an answer to the author as bytes.

### How nodes are named

**The module never sees or computes a content hash.** It names a node by the digest of its top in the tree. A node's bytes hold the tree digests of the nodes
below it, and its content links are those nodes' content hashes, in the same order. So the host can always find the node for a digest that it was asked for: it is a
link of a node it has just handed over. New nodes come with the lower ones first, so the host hashes each and fills in the links above.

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
- In a private state a node has the plain rows, as today's nodes do, and the blinded digest of each node below. The secrets are not in it, since the module makes them from the key. The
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

1. Take facts of the topic in log order. Close the batch before a fact that also writes another topic, before a change of the binding, and where somebody
   signs a root. At most 2 MB, 1,024 facts, or a sum of fuel (§5). Where a committee orders, its header closes the batch: `stateBefore` in Chronolog 0.4.0 is the root before each
   batch, and its format name must then be the state tree's, one for public and one for private states. Elsewhere nobody signs roots between checkpoints, so the host cuts as it likes and only a
   checkpoint closes a batch.
2. `run`. The usual answer is `needs`, with everything the facts name: the module reads all payloads first and collects before it judges.
3. Read the nodes side by side, check the signatures natively, ask the authority. Then `more`, and `next` after each fact.
4. Again while there are needs. On a warm instance (below) one round is normal. On a cold one it is one for each level of nodes, 3 at 20,000 accounts, and one more where a row
   leads to another, such as a purchase's rules to a permission.
5. `done`: the tree was changed once for the whole batch. Keep the root, the outcomes and the new nodes.

**How the facts are cut into batches changes nothing.** Two batches after each other give the outcomes and the root of one. Each host may cut as it likes, and a test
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

A late fact, a merged branch or a change of authority can put a fact before others that were already folded.

- The host keeps the root after each batch for as long as the history before it may still change. That is 64 bytes a batch, and the nodes that only it needs: at most what
  the batch after it replaced, 2.5 MB for 256 payments spread over 20,000 accounts.
- It starts at the last root before the change and runs what follows again: 1,000 payments take about 0.15 to 0.25 s, 100 about 25 ms. The signatures were checked.
- The host may stop early at a fact where **both** hold: the root is the one the old history had there, **and** every later `ask` still has the answer it had. The root alone is not enough: a role
  may have been taken away earlier and the state be equal in between, and then a later fact would keep an outcome it no longer has. So the host keeps the asks and answers of each batch.
  A test changes a role whose first use comes after such an equal root.
- When a base can no longer change, its root is dropped, and the store deletes what no kept root reaches. That works by links, as for other content.
- A change of the authority alone need not run anything again if every answer to an `ask` since then is the same.

The base can be the root of any checkpoint too: a device that opens a log starts from a signed root and loads nodes when they are asked for.

### A judge

Somebody who checks a disputed step calls `judge`: the root before, one fact, and the evidence. Evidence is the tree's own witness form, one path for each row, not whole nodes: 2.9 KB for a payment
instead of 12 KB. A missing node is no question then but the answer "this evidence does not show it".

In a private state the evidence has the keys of this one edit, and the judge goes in this order:

1. Is the hash of the keys the one the signer committed to with the step? If not, the evidence is no evidence, and says nothing about the signer.
2. Do the keys cover the edit (`covered`)? The answers are three. *Missing*: the evidence shows too little. *No*: the signer committed to keys that do not fit, and that is the signer's fault, like a wrong step.
3. Only then the edit is made and its root compared. A wrong key for a new place gives another root and no error, so without 1 and 2 the judge could not tell a wrong rule from a wrong key.

The judge learns what the witness and these keys open: the rows of this one transaction. It never gets the state key.

### Queries and lists

`query` reads by key and works like `run`. No rule can list a table. For lists that people see, such as their objects, a device keeps a table of its own and follows the state with `changes`, which compares two
roots and goes down only where they differ. The rows themselves come out, not whole nodes.

## 5. Fuel, and transactions made to be slow

**An outcome has the fuel that the program's own rules count, and never the meter's.** The meter cannot be in it: the same 256 payments on the same root took 205,518,437, 206,046,084 and
205,306,907 units, depending only on which nodes came along and what lay where in memory. And a formal model can say something about the rules' count, and nothing about a compiler's.

But a program that only counts part of its work can be made to stand still by whoever finds the rest. So there are four parts:

**1. The rules count all work whose size the sender chooses.** For the ledger: the steps of predicates, and a fixed price for each byte that is decoded and hashed, for each signature,
statement and import, for each row that is read or written, and for each predicate the size of what it is shown. All of it but the predicates' steps follows from the transaction
alone. So it is counted before anything is read, and a transaction over the limit is refused by the rules. The prices belong to the rules: they are in the spec, in Lean and in every implementation.

**2. The guard is set from the worst case.** Work by the meter divided by the rules' count is measured over transactions made to be bad. The guard for one transaction is at least four times the worst
found. The table of them belongs here once it is measured.

**3. Hitting the guard does not stop a device.** The transaction is run again alone: on a fresh instance, on the root before it, with exactly the nodes it asks for, and with twice the guard. If that ends, its
outcome counts. If not, the outcome is a refusal by name, `ledger:work_limit`, and the state stays as it was.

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

**What a refusal by the meter costs elsewhere.** `ledger:work_limit` is the only outcome that Lean and a proof cannot check, since it is about a compiled module. A judge has to run
the transaction alone with the meter, as in 3. It changes no state. A proof of a batch leaves such a transaction out and proves nothing about it. A signer who claims it wrongly has left a transaction out, and
re-running shows that.

### All transactions together

The limits so far are for one transaction. They do not keep one sender from filling a batch with 1,024 transactions that each take the most they may.
With 10 million units each, at the worst ratio measured, one such batch would take every replica more than half an hour.

So **whoever orders bounds the sum of fuel, for each batch and for each author in it.** This is something Chronolog has to offer:

- The most a transaction may count is signed in it (`declaredBounds.maxFuel` in a ledger). It covers all that the rules count, not only predicates. A transaction that would count more is refused by the rules.
  So the sum can be known before anything is judged. The module reads it out with `bound`, and Chronolog need not know the format. What cannot be decoded has the price of its bytes.
- The sequence policy of a domain names two numbers: fuel for each batch, and fuel for each author in a batch. The one who orders leaves out what goes over, and it waits for a later batch. Members who check a proposed batch
  refuse one that goes over the first number. Whether one author got too much is the business of whoever orders.
- **It decides when something gets in, and never what comes out.** No outcome depends on it, so it is not in the rules and not in Lean.
- Where nobody orders, a device can only bound its own work: it folds in slices, so that a flood makes it late and does not freeze it.

**An open ledger needs a price beyond that.** Where anybody can make new keys for nothing, a bound for each author bounds nobody, and the bound for each batch then lets a flood crowd out everybody else. Such a ledger must charge
for the fuel that a transaction declares, before it is judged, from an account that has it. Neither Chronolog nor the ledger has that today. Until then a ledger should let only those write whom it knows.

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

- **In Chronolog:** the ledger's use of `chronolog:prolly` and `chronolog:crypto` in a reducer. Also the JSON reducer call of `wasm-pure`, but only if no existing Tendriller page can hold such a
  package, since those pages have to go on opening. That is not confirmed yet (§9).
- **In the ledger:** the TypeScript kernel and reducer, the sandbox shims, the second evaluator, the interpreter's own module, and the prolly tables with their Lean model.

## 9. Open questions for review

1. A domain's `factFuel` counts QuickJS steps and predicates today. For a batch program it should be the rules' count (§5). Does anything else rely on it?
2. A payload should be bytes from the signed record to the module. The record is CBOR and the wire form (`log-wire.ts`) has bytes, but the types say JSON for a command's input. Proposed: a
   command's input may be bytes. Then a payment's 6.1 KB travel as 8.2 KB instead of 12.3 KB.
3. Can any existing Tendriller page hold a `wasm-pure` package with the JSON reducer call? Only if none can, that call may go (§8).
4. The two bounds on fuel (§5): do they fit into the sequence policy, beside its other limits for a batch?

Answered in the review: `query` is enough for effects, and a program needs no results kept by the topic. The committee's header closes a batch where there is one (§4).
