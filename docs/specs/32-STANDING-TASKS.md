# 32 — Paying for standing tasks

**Status:** The contract (`crates/contracts/tasks`), its base with the laws (`crates/contracts/tasks_base`), the model (`formal/tla/StandingTasks.tla`) and the conformance suite (`conformance/tasks-contract.test.ts`) are written (2027-01-02). The kit's plans and the runtime's desk are not part of it.

A task runs again and again while whoever owns it is away: an executor runs it, up to three standbys step in, and a run may pay out of money that was set aside for that. [23](23-VERIFIED-COMPUTE.md) pays for one run that somebody asked for. Here nobody asks for each run, and an entry for every one would cost more than the run. So each executor writes one **beat** in a period, the root of a list in which every run has a leaf, and bills many slots at once. Whoever doubts a slot asks for its leaf.

The task's record, its id, its slots, the leaf and the beat's file are Chronolog's formats (`@chronolog/derivations/standing`, `docs/PRIVATE_COMPUTE_PHASE2-4.md` §4 there). The unpaid form of the same is Chronolog's program `tasks`.

---

## 1. Who believes whom

| | |
|---|---|
| The owner | puts up the money, and states to the contract what a slot costs, when it is due and what runs may pay. Each seat compares that with the record before `take`, since the contract has only the record's id |
| A seat | the executor (seat 0) or a standby (1 to 3), in the record's order. It can read all that the task reads |
| The checkers | an account of several. They run what is contested and record the 40 bytes that come out under the leaf (`recordResult(checkers, leaf, said)`). Nobody else says what is right |
| Anybody | settles, finishes, and carries out an act whose time has come |

What holds as long as fewer checkers lie than their account needs is in §7. A slot about which nobody asks is paid, whatever it was: see §8.

---

## 2. Slots, beats and seats

- Slot `n` is due at `firstMs + n · everyMs`, and never after `untilMs` or the owner's `end`.
- Time is cut into periods of `beatMs`, **one length for the whole contract**. A seat `j` may run slot `n` from `due + j · graceMs`; the run stands in that seat's beat of the period in which that moment lies. The beat is written in the next period, once, or never.
- A beat's entry **declares the file** with the leaves and the sealed outputs, and the contract asks the host whether it does (`declared`). So no root counts whose outputs aren't to be had.
- A seat **serves** the slots that are due from its `take` on and before its `leave`. Each comes once.
- **Who is paid for a slot** is the first seat in the order that serves it and has a beat there. The contract sees that by itself, from the beats, once all that matter are closed. What the beat says of the slot, that seat answers for: a beat without the leaf means that the slot was missed, and no standby has it.
- With standbys, `graceMs` is at least two beats. Then whether an earlier seat has the slot is known when the next one begins, and nobody who waited for that works in vain. That an entry is final some time after it was written is no part of this: a standby waits for that beside.

The last `keep` beats of each executor stay. A bill is refused if a beat it goes by could be gone before the last answer is due.

---

## 3. What is asked of the contract

Codes are those of Spec 23: 1 not named, 2 malformed, 3 not authorized, 4 not found, 5 barred, 6 bond too small, 7 wrong state, 8 too early, 9 too late, 10 more than agreed or than there is, 11 not offered, 12 another seat's slot, or nobody's.

| Operation | Who | Does |
|---|---|---|
| `offer`, `withdraw` | executor | key, `leastPrice` for 10⁹ units and `leastEach` for a slot; puts to the bond and takes from it what isn't locked |
| `begin` | owner | `{ task, seats, price, perSlot, maxUnits, firstMs, everyMs, untilMs, graceMs, escrow, aside, mayPay }`. The deal's id follows from contract, owner and task, so a task comes once with each owner. Refused if a seat doesn't offer that |
| `take`, `leave` | a seat | from when until when it serves |
| `topUp`, `end` | owner | more money; no slot after now |
| `beat` | executor | `{ period, count, root, fileHash }` |
| `bill` | executor | up to 32 lines `{ dealId, first, after, units }`, also of several tasks, and 1,024 slots in all. **Each line is an item of its own** |
| `pay` | a seat | an act, §5. It is an item too |
| `carryOut`, `stop` | anybody; owner or checkers | an act that waits |
| `question` | owner, another seat, checkers | one slot of an item, and one question each. Costs `questionFee`, which is the executor's if it is answered |
| `answer` | whoever has it | the leaf's parts and its proof in the beat |
| `challenge` | who asked | that what was shown is wrong, against a bond of no less than the item's worth |
| `settle` | anybody | the one end of an item, §4 |
| `finish` | anybody | once the task is over for `billMs` and no item is open: what is left goes to the owner |

**A line** names slots `first` up to, and without, `after`. All of them have to be this seat's (§2), and the seat's lines only go up. Each slot costs `perSlot` and `units` at `price`, rounded up, where **every run took at least `units`**: a leaf with fewer can't answer a question. An executor whose runs differ much makes more lines.

**Money.** An item takes its worth out of the task's `escrow` (an act: out of `aside`) and locks `bondBps` of it, more for each bond lost before, and at least `judgeFee`. The lock is for that item alone.

---

## 4. Questions, and the end of an item

One can ask until `windowMs` after the bill. There are `answerMs` to answer, `windowMs` to challenge the answer, and `verdictMs` for the checkers. Whoever settles has to name their note of every leaf that was challenged, whether it is there or not.

| What came of it | Pay | Lock | Question |
|---|---|---|---|
| nobody asked, or all was shown | to the executor (an act: to its payee) | free | fee to the executor |
| somebody wasn't answered | to the owner | a share for who asked, the rest to the owner | fee back |
| the checkers found something else | to the owner | their fee, a share for who asked, the rest to the owner | bond back, fee to the executor |
| they found the same | to the executor | free | the bond: their fee, the rest to the executor |
| they say nothing | to the owner | free | the bond to the executor |

- **One slot takes the whole line,** and it is lost at once. All other questions about it end with it, and a challenger who wasn't wrong has their bond back.
- Each of the owner, the other seats and the checkers has one question to an item. So a friend of the executor can't take a place from anybody.
- What isn't paid goes to the owner's account and not back into the task, so no sum grows there without a bound.
- An executor who lost `maxSlashes` bonds may neither offer, take nor act. What it ran before can still be billed.

---

## 5. A run that pays

`mayPay { to, total, each, periodMs, lateMs, waitMs }` names whom the runs may pay, how much in all and in each period (by the base `rights`), for how long after a slot is due, and whether an act pays at once (`waitMs` 0) or stands announced.

`pay { dealId, slot, payee, amount, opening }` shows the run's leaf, in which the act's hash stands: Chronolog's `actHash(task, n, { kind: 'pay', to, amount })`, the id in hex and the amount as decimal text. It may come before the beat. From when that beat has to be there, one can ask for the leaf for `windowMs`, and **an act whose very leaf isn't in the beat costs its lock**, as does one that the checkers find wrong. What was paid at once stays paid, so the lock and the limits have to fit what it is worth to somebody.

- **Once:** a slot acts only if it is later than every slot that acted before. So no row is kept for each.
- While a question to an act that waits isn't done with, it isn't carried out. Stopped, it was nobody's fault, and the slot can't act again.

Any other act than paying goes by the owner's powers in Chronolog, and the contract has no part in it.

---

## 6. The opening

`Terms { asset, checkers, beatMs, keep, billMs, windowMs, answerMs, verdictMs, bondBps, finderBps, challengeBondBps, judgeFee, questionFee, maxSlashes }`. All times are above 0 and at most 366 days, `challengeBondBps` at least 10,000, `keep` at most 1,024 and enough for `windowMs + answerMs` and four beats more. A task needs `graceMs · standbys + 3 · beatMs ≤ billMs`, so the last seat has a beat's time to bill.

Rows: `terms`; `exec/<id>` and `kem/<id>`; `deal/<id>`, and `past/<id>`, which stays; `beat/<executor><period mod keep>`; `item/<id>`. The records are those of `crates/contracts/tasks/src/lib.rs`, which owns them. Preimages: `chronolog-ledger/tasks/{deal,line,act}/v1`, each with a zero byte.

**No copy of Chronolog's crate `standing`.** The contract needs two things of it: when a slot is due, which its base proves again for itself, and the bytes of a leaf, which are one line over the host's hash. `conformance/tasks-contract.test.ts` takes leaves, act hashes and times from Chronolog's npm package and beats from its state tree, and the contract has to accept them. So the crates here hold nothing of Chronolog's but the tree, as before.

---

## 7. What is proved, and where

**In Lean, over the Rust itself** (`crates/contracts/tasks_base/proof/TasksBaseProof.lean`):

| Law | |
|---|---|
| `tasks_keep` | over any steps in any order, what came in is what went out and what the rows say that there is; the bond has a lock for every open item, and never less than that |
| `line_silent`, `line_wrong` | a question that nobody answered in time, or a leaf that the judges found wrong, takes the whole item: no pay, no lock back, whatever else was asked |
| `line_honest` | if every question was answered and the judges found the same wherever they were asked, all is paid and the lock is free |
| `seat_order`, `paid_once` | whoever is paid for a slot is the first who ran it, and no other seat can be |
| `billed_once` | no seat bills a slot twice |
| `act_once` | slots act in rising order, so each at most once |
| `ends_come` | once the longest wait is over since the last that was said, every item ends |
| `beat_after_turn`, `closed_for_good`, `there_to_answer`, `turn_after_beats` | no run that hasn't begun stands in a beat; a missing beat stays missing; a beat is there as long as somebody has to answer with it; two beats of grace are enough for a standby |

`act_within` needs no proof of its own: an act goes through `rights::take`, whose `never_more` and `never_more_in_a_period` say it.

**In TLA** (`formal/tla/StandingTasks.tla`), for what goes over several slots and seats, while owner, seats and whoever asks lie, sleep or agree, and the checkers say the truth or nothing. Each variant leaves one rule out and has to fail: `-onebond`, one bond for all bills; `-silence`, silence pays; `-unbounded`, any number of slots can be billed; `-anyseat`, a beat is enough to be paid; `-shortgrace`, a grace of one beat; `-nofile`, a beat without its file; `-cheap`, a challenge for less than the pay.

**Tested, not proved:** that rows, hashes, tree proofs and payments are what these functions are told (`crates/contracts/tasks/src/tests.rs`, and the conformance suite in the runner of a replica).

---

## 8. What this doesn't do

- **A bill that nobody asks about is paid.** Who can look is the owner's device when it is on, and the other seats. A standby that is the executor's friend never asks. So a page says "checked by …", and never "checked".
- **No pay for spot checks.** The design let a standby bill the slots that it ran again. But both have the same key, so both have the same leaf: a standby reads it off in the executor's beat, and the contract would pay for a copy. What a standby earns by looking is `finderBps` of a lost bond. Who wants paid checks has the market of Spec 23, where peers say what they found before they see it.
- **Two leaves for one slot** in one beat: the executor delivers one output and answers with another. The owner's device finds both by their leaves, and the contract takes no notice.
- **Tasks that run when a row changes** (`when.row`) aren't served. When their slots are due follows from states of another domain, which this contract would have to be shown one after the other. They run unpaid in Chronolog's program.
- Runs split between machines, and calls of a model, which don't repeat.

---

## 9. Where the design was changed

The design is `docs/PRIVATE_COMPUTE_PHASE2-4.md` §4.6 in Chronolog.

| There | Here, and why |
|---|---|
| `beatMs` is each executor's offer | the contract's. An offer that changes would move slots from one beat to another after they ran |
| a line says how many were `done` | which ones, from and up to. With a count, whoever did 167 of 168 loses the line over the one they never claimed, and nobody can see that two seats bill the same slot |
| `units` for a line | at least so many for every slot. A sum can't be held against one leaf |
| a slot is paid to the first "whose beat has it" | the first with a beat there. Whether a beat has a leaf nobody knows without asking, so who is paid would depend on who asks |
| any `graceMs` of a minute or more | two beats. With less a standby runs what the executor's beat then has, for nothing |
| `begin` locks a bond for each seat | no lock before there is a bill. No rule ever took that one, and it kept bonds from work |
| `take` within `takeMs` | at any time, and `leave`, without which a seat was bound until the end of the task |
| `perPeriod` for work | gone. Slots come at a fixed rate and each is paid once, so it follows from what one may cost |
| `settle` for a whole bill | for each line. One contested line would hold up 255 others, and an entry can't name whom all of them pay |
| a bond for bills | for acts too, and questions about them, in the same way |
| a row for each act | a number that only goes up |
| the paid `check` of a standby | §8 |
