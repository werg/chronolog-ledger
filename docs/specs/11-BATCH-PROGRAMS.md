# The ledger as a batch program

The ledger's rules are one WebAssembly module that a topic of a log is bound to. **The runner is Chronolog's,** and so is its description: `docs/BATCH_PROGRAMS.md` there has the messages, the words, the limits and what happens when a program fails. This page says what the ledger's module answers, and what of it belongs to the rules. The rules are in `crates/ledger/src`, and the module is `crates/ledger/module`.

## 1. The idea

- **The module is a function.** The same roots and the same entry give the same outcome and the same new roots. It can ask about the state of its own topics, and there is no clock, no randomness and no store.
- **The rules don't know where a row comes from.** They take one entry and something that answers for rows (`Tables`), and give what is to be written. Only the thin shell around them says Chronolog's words. So the same rules run in the suites on plain rows, without a tree.
- **Each entry is a call of its own**, with the memory the module was compiled with. How entries are cut into batches changes nothing, and nor does it matter whether an instance is warm or fresh.
- **What isn't at hand is never absent.** The call ends there, the runner fetches it, and the call begins again. The rules never learn of it.
- **The log's authority gives nobody a power in it.** Who may do what in the ledger stands in the ledger's state. The program is told of no members either, so whoever administers a log can keep somebody from writing, and never take their money.

## 2. The messages

| Asked | Answered |
|---|---|
| `about` | its interfaces (`ledger/read/1` for `query`, `ledger/rows/1` for `changes`, and `ledger/transaction/1`, the form of what it takes), what it `adopts` ([12-CHANGING-THE-PROGRAM.md](12-CHANGING-THE-PROGRAM.md)), its table of `amounts` (`balances`), and `approves: true`: no entry counts unless its author agreed to its command |
| `bound` | from an entry's bytes alone: `fuel`, the most it may take; `uses`, the topics it can reach, each with `read`, `write` or `add`; `signers`, by id, whose signatures it holds beside its author's |
| `run` | `code`, `accepted` or a refusal; the `stage` at which it was decided; whether that `lasts`; an `answer` to the author. What changes it writes by the runner's words |
| `start` | the first state, from a genesis ([Spec 05 §4](05-AUTHENTICATED-STATE-AND-WITNESSES.md)), or `refused` |
| `query` | an answer in `ledger/read/1` |
| `changes` | the rows that differ between two states of a topic, table by table, 256 at a time |

- **An entry's time is the one that counts**, and the program never hears of another: where a log orders in batches, that of the batch. Whatever runs out is compared with it, or an old date would bring back what has run out.
- **The author** is the key that signed the entry, in a private domain the inner one; that signature counts for what the entry holds ([03-RESOURCES-AND-AUTHORITY.md](03-RESOURCES-AND-AUTHORITY.md) §2.1). The ledger takes nothing with a `seal`: such an entry is refused as `codec:invalid_cbor`.
- **Money that comes in is only added.** An account that an entry pays into and doesn't look at is used with `add`, so payments to one person don't wait for each other.
- **It asks for all its rows at once** (`soon`), before it judges, so that a device that lacks some fetches them in one go.
- **Contracts and other ledgers' steps** are asked by the words `ask` ([Spec 04 §5](04-PROGRAMS.md)) and `verdict` ([Spec 07](07-DISPUTES.md)).
- **Faults:** `message`, `config`, `interface`, and `state` for rows that no version of the program wrote or that the rules read without counting them. Nothing was decided then, and nobody may record it as an outcome.

## 3. Its states

Each topic has a state tree of its own (Spec 05 §2). How a tree lies in content nodes, and that no root and no outcome depends on it, is Chronolog's.

## 4. What is part of the rules

### What counts as written

In a private state the root also depends on which places were written, since a place that is written comes under the current key and all others stay under theirs. So every implementation does the same:

- **A table can be emptied in one write**, whatever it holds: `drop` of its name, and then the rows of the new period are set. A table that is empty already is not emptied again.
- **What a transaction leaves as it found it, it does not write.** That is judged by the row before the whole transaction and the row after it, and not by what the rules did in between. A payment from an account to itself does not write its balance.
- **What a transaction changes is written,** also if a later one of the same batch changes it back.
- **A refused transaction writes what its refusal leaves behind,** and nothing if it leaves nothing.

That the cut into batches changes no root in spite of this is the runner's part. In a public state none of it can be seen.

### A judge

Whoever checks a disputed step has Chronolog's runner judge it (`judge`, for another program `verdict`): it runs the module on the roots before the step, the entry, and the evidence, which is for each topic the tree's own witness of all that was read and written, and the long rows. The module notices nothing of that. **It goes from bytes to bytes.** What is missing is no question then but an answer.

The verdict says one of four things: `none`, this is no evidence for this step; `short`, it shows too little; `keys`, the signer committed to keys that do not fit; or `outcome`, with what the entry comes to and the roots after it. Home compares that with what was claimed.

In a private state the evidence has the keys of this one edit (`editKeys`), and `committed` is the hash of them that the signer put into the step. The judge goes in this order:

1. Is the hash of the keys the one the signer committed to? If not, the evidence is no evidence (`none`), and says nothing about the signer.
2. Do the keys cover the edit? *Missing* is `short`. *No* is `keys`: that is the signer's fault, like a wrong step.
3. Only then the edit is made and its root compared. Without 1 and 2 the judge could not tell a wrong rule from a wrong key.

**A step that needed a verdict itself gets none here,** or it would go on without end. Contracts it asks are run again: their bytes are rows of the state, so they are in the evidence. A signature counts only if the entry that asks names its signer.

Whoever judges learns the rows of this one transaction and never gets the state's own keys.

## 5. Fuel, and transactions made to be slow

**An entry counts what the rules say of its bytes, and may take no more than that.** The runner counts every instruction and every word, in the same fuel, and warm and cold devices come to the same. But nobody could know beforehand what an entry will take, and those who order have to. So the rules say it (`bound`), and the runner ends whatever goes over with `program:work_limit`, which changes no state.

**1. The rules count all work whose size the sender chooses** ([Spec 03 §2.2](03-RESOURCES-AND-AUTHORITY.md)): a fixed price for each byte, each row and each thing that is asked, and for each ask the fuel that it names, whether its program takes it or not. That includes rows that turn out not to be there. The prices are in Lean and in Rust (`Work.lean`, `work.rs`), and the suites compare them.

**2. The prices are set from the worst case.** `conformance/work.test.ts` runs transactions made to be bad (`bad-transactions.ts`) in the runner, and each may take at most half of what it counts. The dearest on 27 December 2026:

| What was made to be slow | Fuel it took | What it counts | Part |
|---|---:|---:|---:|
| 32 units made | 3,050 | 8,055 | 0.38 |
| As many steps as fit, shown to a home, beside the 200,000 for the verdict | 74,754 | 201,908 | 0.37 |
| 8 assets defined | 668 | 1,887 | 0.35 |
| 64 accounts | 2,380 | 8,396 | 0.28 |
| 16 statements | 8,172 | 28,958 | 0.28 |
| 32 rows laid | 1,979 | 7,838 | 0.25 |

It is measured in the runner's own fuel, so load and machine change nothing in it; another build of the module can.

**3. Nothing may ever count more than `bound` said,** or the sums below bound nothing. That is proved (`bound_holds`), and the suites check it on every transaction they make. It is asked about anything somebody sends, so it answers for bytes that are no transaction too. A payload whose bytes alone cost more than the ledger allows is not decoded.

**`program:work_limit` is the only outcome that Lean can't check,** since it is about a compiled module. An honest transaction never meets it.

**Whoever orders bounds the sum of fuel, for each batch and for each author in it.** The limits so far are for one transaction and don't keep one sender from filling a batch. What goes over waits for a later batch. *Waiting is not harmless:* an entry kept out for longer than the domain's window comes in as `late`, and such a payment does not happen. So whoever fills the batches could stop others that way. The bound for each author is there against that.
