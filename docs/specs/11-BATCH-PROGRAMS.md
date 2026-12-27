# The ledger as a batch program

The ledger's rules are one WebAssembly module. It takes several entries at once, as bytes, on states it knows only by their roots. **The host is Chronolog's,** and so is the description of it: `docs/BATCH_PROGRAMS.md` there says what a caller does, how topics and nodes are handled, what happens when a program fails, and what is counted. This page says what the ledger's module answers, and what of it belongs to the rules. The code is `crates/ledger/src/program.rs` and `messages.rs`; the module is `crates/ledger/module`.

## 1. The idea

- **The module is a function.** The same roots and the same entries give the same outcomes and the same new roots. It has no imports: no clock, no randomness, no store.
- **It says what it lacks.** Instead of an answer it may return a list of what it needs: nodes of a state, signatures to check, what a contract's program answers, and what another ledger's program says to a step. The host brings them, all at once, and goes on with the call.
- **The log's authority gives nobody a power in it.** Who may do what in the ledger stands in the ledger's state. An entry can show it that its author is a member of the log, and that makes some work free where the ledger takes fees ([Spec 20 §2.5](20-FOUNDATION-COMPLETENESS.md)). So whoever administers a log can take away somebody's share of free work, and never their money.
- **How entries are cut into batches changes nothing,** and nor does it matter whether an instance is warm or fresh.

## 2. The messages

A message is canonical CBOR: a map with texts as keys. `kind` names it. Bytes are byte strings, digests have 32 of them, and a field that does not apply is left out. A message with a field too many, or in the wrong place, is a `fault`.

`config` is the binding's, as bytes. `place` is `{ log, domain, creator, module }`, said by the host, so a binding can't lie about it. A topic comes as `{ name, root }`; without a root nothing is in it.

| Asked | With | Answered |
|---|---|---|
| `about` | | `about`: its interfaces (`ledger/read/1` for `query`, `ledger/rows/1` for `changes`, and `ledger/transaction/1`, the form of what it takes), what it `adopts` ([12-CHANGING-THE-PROGRAM.md](12-CHANGING-THE-PROGRAM.md)), its `guard` (§5), and `approves: true`: no entry counts unless its author agreed to its command |
| `bound` | `facts`: each `payload` and `seal` | `bounds`, for each: `fuel`, the most it can count; `room`, the most memory it can take; `uses`, the topics it can reach, each with `read`, `write` or `add`; `signers`, by id, whose signatures it holds beside its author's |
| `start` | `genesis` | `topics`: the names of those it begins with; asked again with these, `done`. Or `refused` |
| `run` | `topics`, `facts`, `sinceMs`, `each`, `trace`, `neighbours` | `done` |
| `merge` | `topic`, `adds`: what was only added to it meanwhile | `done` |
| `judge` | `topics`, `fact`, `evidence`, `editKeys`, `committed` (§4) | `verdict` |
| `query` | `topics`, `interface`, `ask` | `answer` |
| `changes` | `from`, `topic`, `interface` | `rows`, several times |
| `more` | the answers to the last `needs`, in its order | |
| `next` | | judges the next entry, or gives the next part |

- **A `fact`** is `{ id, author, atMs, payload, seal }`. `id` is the entry's, `atMs` is the time that counts, and the program never hears of another: where a log orders in batches, that of the batch. Whatever runs out is compared with it, or an old date would bring back what has run out. If it goes back from one entry to the next, that is the fault `time`, and no refusal. `author` is the key that signed the entry, in a private domain the inner one; that signature counts for what the entry holds ([03-RESOURCES-AND-AUTHORITY.md](03-RESOURCES-AND-AUTHORITY.md) §2.1). `payload` is the command's input. The ledger takes nothing with a `seal`: such an entry is refused as `codec:invalid_cbor`.
- **`needs`** has `nodes`, `signatures`, `asks` and `modules`. A node is named by its topic, its digest, and which link of which node it is (`from`, `at`); `wrong` says that the bytes given for it last time were not that node. A signature is `{ by, message, signature }`, where `by` is the principal's id and the key is for the host to have, and the message may have any length. An ask is `{ fact, module, instructions, message }`: which entry asks, a program by its name, and a message to it. With `instructions` it is a contract that may take so many, its bytes stand in `modules` once for each call, and it is answered with what the contract said, or null if that was nothing. Without them it is the `judge` message for the rules of another ledger, and is answered with their verdict, or null.
- **A node may come with `content`,** the contents its rows name. No row of the ledger names any, so a node with some is `wrong`.
- **An outcome** has `accepted` or a refusal as `code`, the `stage` at which it was decided, the `fuel` it counted, and an `answer` to the author.
- **`done`** has the new roots, by the number of each topic, and the new nodes; with `each` the states after every entry, and with `trace` what a judge gets.
- **Faults:** `message`, `config`, `interface`, `state` (tables that no version of the program wrote), `topics` (an entry needs a topic that was not given), `key` (no key given opens a place), `neighbours`, `time`, `memory`. Nothing was decided then, and nobody may record it as an outcome.

Loading and judging are kept apart, because only judging counts for the guard (§5):

```text
run  → needs | ready
more → needs | ready            takes the nodes in and says what is still missing
next → judged                   judged exactly one entry
     | needs                    a row led to one that is not there; the attempt is given up and does not count
     | done                     after the last one: changes each tree once for all of them
```

## 3. Its states

Each topic has a state tree of its own (Spec 05 §2). How a tree lies in content nodes, and that no root and no outcome depends on it, is Chronolog's (`docs/STATE_TREE.md`, `docs/BATCH_PROGRAMS.md`). A bad copy of a node is checked against the digest above it and counts as missing; it is never a refusal.

## 4. What is part of the rules

### What counts as written

In a private state the root also depends on which places were written, since a place that is written comes under the current key and all others stay under theirs. So every implementation does the same:

- **A table can be emptied in one write**, whatever it holds: the edit sets its place to an empty map, or to one with only the rows put in since. The root is the same as if each row had been taken out. A table that is empty already is not emptied again, since under a new state key that would give another root.
- **What a transaction leaves as it found it, it does not write.** That is judged by the row before the whole transaction and the row after it, and not by what the rules did in between. A payment from an account to itself does not write its balance.
- **What a transaction changes is written,** also if a later one of the same batch changes it back. The batch then sets the row to what it was.
- **A row that one transaction puts in and a later one takes out is taken away** by the batch, though it was not there before.
- **A refused transaction writes what its refusal leaves behind,** and nothing if it leaves nothing.

So a batch makes one edit of all rows that any of its transactions wrote, each with its last value. That gives the same root as one edit for each transaction, and so the cut into batches still changes nothing. In a public state none of this can be seen.

### A judge

Whoever checks a disputed step asks `judge` with the roots before it, the entry, and the evidence: for each topic the tree's own witness of all that was read and written, and the bytes of long rows. **It goes from bytes to bytes.** What is missing is no question then but an answer.

The `verdict` says one of four things: `none`, this is no evidence for this step; `short`, it shows too little; `keys`, the signer committed to keys that do not fit; or `outcome`, with what the entry comes to and the roots after it. The host compares that with what was claimed.

In a private state the evidence has the keys of this one edit (`editKeys`), and `committed` is the hash of them that the signer put into the step. The judge goes in this order:

1. Is the hash of the keys the one the signer committed to? If not, the evidence is no evidence (`none`), and says nothing about the signer.
2. Do the keys cover the edit? *Missing* is `short`. *No* is `keys`: that is the signer's fault, like a wrong step.
3. Only then the edit is made and its root compared. Without 1 and 2 the judge could not tell a wrong rule from a wrong key.

**Each question the judge asks, with the answer it was given, is part of what the verdict says.** Whoever relies on a verdict has to have checked each answer, or have it shown as well. No answer is ever a silent assumption. A module that is itself asked this way gets no such answers from a third.

The judge learns the rows of this one transaction and never gets the state's own keys.

## 5. Fuel, and transactions made to be slow

**An outcome has the fuel that the rules count, and never the meter's.** The meter depends on which nodes came along and what lay where in memory. And a formal model can say something about the rules' count, and nothing about a compiler's. But a program that counts only part of its work can be made to stand still by whoever finds the rest. So:

**1. The rules count all work whose size the sender chooses** (Spec 03 §2.2): a fixed price for each byte, each row and each thing that is asked, and for each ask the units that it names, whether its program takes them or not. All of it follows from the transaction alone, so it is counted before anything is read. That includes rows that turn out not to be there. The prices are in Lean and in Rust (`Work.lean`, `work.rs`).

**2. The guard is set from the worst case.** `conformance/work.test.ts` runs transactions made to be bad (`bad-transactions.ts`), each in company under the guard and alone under twice the guard. The guard is **2,000 instructions a unit**; the worst found took 447 (2026-12-24). The test holds every one of them to a fourth of the guard.

| What was made to be slow | Instructions a unit |
|---|---:|
| Programs of 256 KiB added, one or four | 384 to 447 |
| A mebibyte of steps shown | 307 |
| Units made, assets defined | 282 to 283 |
| 32 rows laid, or as many taken from one | 242 to 274 |
| A mebibyte of signers, or of statements | 227 to 253 |
| 64 accounts | 207 |
| Things that lay rows and pay | 184 |
| `bound` itself, at worst | 193 |
| **Everyday transactions, for comparison** | **around 220** |

What a contract computes isn't in here. An ask names how many units its program may take, each of 500 instructions, and Chronolog's host holds it to that ([Spec 04 §5](04-PROGRAMS.md)).

**3. Memory in the same way.** `bound` says from the bytes how much a transaction can take at most (`room`): 16 MiB beside the state, 8 bytes for each of its own, and 256 KiB for each row it can reach, with the nodes above it. How many rows those are is a plain sum over its parts, in Lean and in Rust, and the suites compare the two. What asks for more than a log's devices have is refused before anything is read.

**4. Nothing may ever count more than `bound` said,** or the sums below bound nothing. That is proved (`bound_holds`), and the suites check it on every transaction they make. It is asked about anything somebody sends, so it answers for bytes that are no transaction too. A payload whose bytes alone cost more than the ledger allows is not decoded.

**Hitting the guard does not stop a device.** Chronolog's host runs the entry again alone with twice as much, and if that isn't enough its outcome is `program:work_limit`. That is the only outcome that Lean and a proof can't check, since it is about a compiled module. It changes no state.

**Whoever orders bounds the sum of fuel, for each batch and for each author in it.** The limits so far are for one transaction and don't keep one sender from filling a batch. What goes over waits for a later batch. *Waiting is not harmless:* an entry kept out for longer than the domain's window comes in as `late`, and such a payment does not happen. So whoever fills the batches could stop others that way. The bound for each author is there against that.

**Whose keys a log needs, `bound` says too** (`signers`): of those who signed the body, a statement or a state it brings, and of those who signed something in its evidence. *A log takes an entry in only when it has all their keys.* No program can tell a key that is still on its way from one that never was, so without this rule somebody could name a signer who doesn't exist, and once that entry is ordered every replica would wait for ever. A program asks about no one else (the suites check it on every transaction they make). If another ledger's program does, home has no answer from it, which shows nothing for either side.

**An open ledger needs a price beyond that.** Where anybody can make new keys for nothing, a bound for each author bounds nobody ([13-people.md](13-people.md) §8).

## 6. What the earlier form of this page had

It was the proposal from which Chronolog built its host. Where its parts went:

| Part | Now |
|---|---|
| Batches, pending writes, history that changes, instances, nodes and their size | Chronolog's `docs/BATCH_PROGRAMS.md` and `docs/STATE_TREE.md` |
| One root for a ledger | a root for each topic (Spec 05 §2) |
| `describe`, what an operation does in words | `query`, by an interface of the program's own; the ledger offers none yet |
| `onConflict` | nothing: the order is fixed, the later entry is judged on what the earlier one left, and its `answer` tells the author |
| The state of other topics in a reducer | the topics that `bound` names |
| `tx.importedFrom`, where an operation taken over from another log came from | not in a batch program. A reducer in JavaScript has it |
| Measurements of a throwaway module with one tree | to be made again with the module as it is |
