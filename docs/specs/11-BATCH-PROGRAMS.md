# The ledger as batch programs

A ledger is WebAssembly modules, one below the other: its rules, its money book, and each contract. A topic of a log is bound to the first, and each of the others has a topic below that. **The runner is Chronolog's,** and so is its description: `docs/BATCH_PROGRAMS.md` there has the messages, the words, the limits, how programs lie below each other and what happens when one fails. This page says what the ledger's modules answer, and what of it belongs to the rules.

| Module | What it is written in | Its topic |
|---|---|---|
| the rules | `crates/rules`, `crates/rules/module` | the ledger's own |
| the money book | `crates/book`, `crates/book/module` | `book` |
| a contract | any language; the kit's in `crates/contracts` on `crates/contract` | `book/thing/<id>` |

## 1. The idea

- **The module is a function.** The same roots and the same entry give the same outcome and the same new roots. It can ask about the state of its own topics, and there is no clock, no randomness and no store.
- **The rules and the book don't know where a row comes from.** They take one entry and something that answers for rows, and give what is to be written. Only the thin shell around them says Chronolog's words. So the same rules run in the suites on plain rows, without a tree.
- **Each entry is a call of its own**, with the memory the module was compiled with. A module starts with 320 KiB (`crates/door`), since clearing more would cost each entry more than most of them reckon. How entries are cut into batches changes nothing, and nor does it matter whether an instance is warm or fresh.
- **What isn't at hand is never absent.** The call ends there, the runner fetches it, and the call begins again. The rules never learn of it.
- **The log's authority gives nobody a power in it.** Who may do what in the ledger stands in the ledger's state. The program is told of no members either, so whoever administers a log can keep somebody from writing, and never take their money.

## 2. The messages

An entry goes down through the layers and up again. On the way down (`admit`) each looks at what it can judge from bytes and its own state, and says what those below are given. A program with nothing below it is asked once (`run`). On the way up (`settle`) each hears what those below it came to, and writes. One no anywhere, and nothing is written.

| Asked | The rules | The book |
|---|---|---|
| `about` | `ledger/rules/1` for `query`, `ledger/rows/1` for `changes`, `ledger/transaction/1`, the form of what they take; `book` stands below; `approves: true`: no entry counts unless its author agreed to its command | `ledger/book/1`, `ledger/rows/1`; its table of `amounts` (`balances`); `thing/*` stand below |
| `bound` | from the entry's bytes alone: `fuel`, the most it may take, with all below; `uses`, their own topics, each with `read` or `write`; that they ask the `book` | the same for the topics of the book, some with `add`; `signers`, by id, whose signatures it holds beside its author's; which contracts it asks, with what and how much fuel |
| `admit` | the form, and which rules the entry was signed for; the signatures and announcements go down | who signed, for which ledger and time, that it is new; what each contract is told goes down |
| `settle` | whom of those that money left somebody has frozen; freezes and releases | what the contracts answered; the deal is struck and written |
| `start` | the book begins, with its genesis | the first state, from a genesis ([Spec 05 §4](05-AUTHENTICATED-STATE-AND-WITNESSES.md)); the contracts in it begin |
| `query` | [Spec 05 §5](05-AUTHENTICATED-STATE-AND-WITNESSES.md) | the same |
| `changes` | the freezes that differ between two states of a topic | the rows that differ, table by table, 256 at a time |

What a contract is asked and answers is in [Spec 04](04-PROGRAMS.md).

- **An entry's time is the one that counts**, and the program never hears of another: where a log orders in batches, that of the batch. Whatever runs out is compared with it, or an old date would bring back what has run out.
- **The author** is the key that signed the entry, in a private domain the inner one; that signature counts for what the entry holds ([03-RESOURCES-AND-AUTHORITY.md](03-RESOURCES-AND-AUTHORITY.md) §2.1). Where others check the ledger, it doesn't, and everybody signs the deal itself.
- **Money that comes in is only added.** An account that an entry pays into and doesn't look at is used with `add`, so payments to one person don't wait for each other.
- **The book asks for all its rows at once** (`soon`), before it judges, so that a device that lacks some fetches them in one go.
- **One verdict on another ledger's step** can be asked for, by the word `verdict`. Only the contract `watch` does ([Spec 07](07-DISPUTES.md)).
- **Faults:** `message`, `config`, `interface`, and `state` for rows that no version of the program wrote or that the rules read without counting them. Nothing was decided then, and nobody may record it as an outcome.

## 3. Its states

Each topic has a state tree of its own (Spec 05 §2), and one hash covers a topic with all below it. How a tree lies in content nodes, and that no root and no outcome depends on it, is Chronolog's.

## 4. What is part of the rules

### What counts as written

In a private state the root also depends on which places were written, since a place that is written comes under the current key and all others stay under theirs. So every implementation does the same:

- **A table can be emptied in one write**, whatever it holds: `drop` of its name, and then the rows of the new period are set. A table that is empty already is not emptied again.
- **What a transaction leaves as it found it, it does not write.** That is judged by the row before the whole transaction and the row after it, and not by what the rules did in between. A payment from an account to itself does not write its balance.
- **What a transaction changes is written,** also if a later one of the same batch changes it back.
- **A refused transaction writes what its refusal leaves behind,** and nothing if it leaves nothing.

That the cut into batches changes no root in spite of this is the runner's part. In a public state none of it can be seen.

### A judge

Whoever checks a disputed step has Chronolog's runner judge it (`judge`, for another program `verdict`): it runs the module on the roots before the step, the entry, and the evidence, which is for each topic the tree's own witness of all that was read and written, and the long rows. For a program below another it is told what the one above gave it (`given`), so a money book is judged without the rules above it. The module notices nothing of that. **It goes from bytes to bytes.** What is missing is no question then but an answer.

The verdict says one of four things: `none`, this is no evidence for this step; `short`, it shows too little; `keys`, the signer committed to keys that do not fit; or `outcome`, with what the entry comes to and the roots after it. Home compares that with what was claimed.

In a private state the evidence has the keys of this one edit (`editKeys`), and `committed` is the hash of them that the signer put into the step. The judge goes in this order:

1. Is the hash of the keys the one the signer committed to? If not, the evidence is no evidence (`none`), and says nothing about the signer.
2. Do the keys cover the edit? *Missing* is `short`. *No* is `keys`: that is the signer's fault, like a wrong step.
3. Only then the edit is made and its root compared. Without 1 and 2 the judge could not tell a wrong rule from a wrong key.

**A step that needed a verdict itself gets none here,** or it would go on without end. Contracts it asks are run again: which program each has is in the evidence, and its bytes are content of the log that asks. A signature counts only if the entry that asks names its signer.

Whoever judges learns the rows of this one transaction and never gets the state's own keys.

## 5. Fuel, and transactions made to be slow

**An entry counts what its programs say of its bytes, and may take no more than that.** The runner counts every instruction and every word, in the same fuel, and warm and cold devices come to the same. But nobody could know beforehand what an entry will take, and those who order have to. So each program says it (`bound`), and the runner ends whatever goes over with `program:work_limit`, which changes no state.

**1. Rules and book count all work whose size the sender chooses** ([Spec 03 §2.2](03-RESOURCES-AND-AUTHORITY.md)): a fixed price for each byte, each row and each contract that is asked, and for each ask the fuel that it names, whether its program takes it or not. Most of a price is evidence: the runner takes 125 instructions for each byte that a judge could need, on every ledger alike. That includes rows that turn out not to be there. The prices are in Lean and in Rust (`Work.lean`, `work.rs`), and the suites compare them.

**2. The prices are set from the worst case.** `conformance/work.test.ts` runs transactions made to be bad (`bad-transactions.ts`) in the runner, beside all shared scenarios, and each has to leave at least a quarter of what it counts. The dearest on 28 December 2026:

| Entry | Fuel it took | What it counts | Part |
|---|---:|---:|---:|
| 8 assets defined | 2,913 | 3,917 | 0.74 |
| a unit destroyed that can be frozen | 1,396 | 2,102 | 0.66 |
| 32 units made | 16,237 | 26,087 | 0.62 |
| a payment of all that an account has | 1,262 | 2,093 | 0.60 |
| two owners trade | 1,926 | 3,435 | 0.56 |

No more has to be left over, since the evidence is counted for what is touched, and not for how large the state around it is.

It is measured in the runner's own fuel, so load and machine change nothing in it; another build of the module can.

**3. Nothing may ever count more than `bound` said,** or the sums below bound nothing. The runner sees to that whatever a module answers, and in Lean what an entry counts is a function of its bytes alone (`fuel_counted`, `fuel_bounded`). It is asked about anything somebody sends, so it answers for bytes that are no transaction too. A payload whose bytes alone cost more than the ledger allows is not decoded.

**`program:work_limit` is the only outcome that Lean can't check,** since it is about a compiled module. An honest transaction never meets it.

**Whoever orders bounds the sum of fuel, for each batch and for each author in it.** The limits so far are for one transaction and don't keep one sender from filling a batch. What goes over waits for a later batch. *Waiting is not harmless:* an entry kept out for longer than the domain's window comes in as `late`, and such a payment does not happen. So whoever fills the batches could stop others that way. The bound for each author is there against that.
