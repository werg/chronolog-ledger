# 23 — Paying for computation

**Status:** The contract (`crates/contracts/compute`), its base with the laws (`crates/contracts/compute_sla`) and the model (`formal/tla/ComputeMarket.tla`) are written (2027-01-02). The plans and the desk are the kit's and the runtime's (`packages/kit/src/compute.ts`, `packages/runtime/src/compute-desk.ts`).

Somebody pays to have a program run, and can't see whether it was. Here the executor puts up a bond for each job, and a coin that neither side can foresee says whether others run it again, and who. If they all say the same it is settled. If not, judges run it, and whoever was wrong pays them.

This works for runs that repeat to the byte: programs under Chronolog's runner. What a run is, its request, its box and its output are Chronolog's formats (`packages/derivations/src/runs.ts` there), and the ledger adds none. **Calls of a language model don't repeat, and there is no check for them here** (§7).

---

## 1. Who believes whom

- **The executor** reads the input in plaintext and is bound by the bond.
- **Peers** are executors who also check. A peer who is drawn **reads the input in plaintext** too. Nobody can make them forget it.
- **The judges** are the members of the market's `checkers` account. So many of them have to agree as that account says. They only work if somebody differs, or if the buyer wanted them in any case (`wait: 1`). More liars among them than the account bears can take anybody's bond.
- **The buyer** chooses how many peers (`peers`, 0 to 3) and how often (`chanceBps`). `peers: 0` means that only their own device checks.

What is claimed of a run is 40 bytes: 32 of the result's hash, and the units of fuel, big-endian. Two values are no results: 40 bytes `ff` say that the run is as claimed and its output can't be had or opened, and 40 bytes `ee` that a peer couldn't open what it was given to work with. The executor may claim neither: else whoever delivers nothing would agree with the judges and be paid.

---

## 2. The course of a job

| | Who | Wish | |
|---|---|---|---|
| 1 | buyer | `ask` | takes the escrow and the pay for the checks, locks the executor's bond, and keeps the hash of a secret coin |
| 2 | executor | `claim` or `refuse` | only a hash of what it claims |
| 3 | buyer | `toss` | the coin. It and the claim's hash say whether peers check, and which |
| 4 | executor | `open` | to those who were drawn, if the input is sealed |
| 5 | each of them | `report` | again only a hash |
| 6 | executor | `show` | what it claimed, and the output |
| 7 | each of them | `show` | what it reported, and whether it got the output (`delivered`) |
| 8 | judges | | only if somebody differs: they record the 40 bytes in their account |
| 9 | anybody | `settle` | |

```mermaid
stateDiagram-v2
    [*] --> open: ask
    open --> [*]: refuse, or nobody claims
    open --> claimed: claim, with peers
    open --> ready: claim, without
    claimed --> drawn: toss
    claimed --> ready: nobody drawn, or no toss in tossMs
    drawn --> ready: all have reported, or their time is over
    drawn --> [*]: no opening in openMs
    ready --> shown: show
    ready --> seen: show, and some have reported
    ready --> heard: show, with wait 1
    ready --> [*]: not shown in showMs
    shown --> [*]: nobody objects in windowMs
    shown --> heard: challenge
    shown --> asked: missing, once
    asked --> shown: show
    asked --> [*]: no answer in showMs
    seen --> heard: all have shown, or their time is over
    seen --> shown: nobody has shown in showMs
    heard --> [*]: all agree, or a note, or none in verdictMs
```

A row says where an entry has brought a job. Where time alone has brought it since is worked out from that (`compute_sla::stage`), so nobody has to write anything for it.

**Nobody can copy.** What is claimed and what is reported are hashes with 32 random bytes in them, and are shown after all reports. Whoever hasn't run it has nothing to say. An executor may still *tell* a friend who is drawn: friends count as not checking.

**Nobody can foresee the draw.** It is a hash of the job, the coin and the claim's hash. The buyer fixed its part with the ask, the executor its own with the claim. The first 8 bytes modulo 10,000 below `chanceBps` mean a check; the next 8 modulo the length of the list are where to begin. From there up to 16 are looked at, and taken if they are not the executor, the buyer, barred, or short of free bond for the stake. A buyer who never tosses gives up the check and its pay goes to the executor.

**The output that isn't there.** Peers look at it before they show. Without a draw the buyer asks for it once more (`missing`), within `windowMs`, without a bond and once. The executor shows the same again within `showMs`, and the window starts anew. No answer ends the job as one that wasn't shown. Whoever has to show that an output is there and doesn't open has `challenge`.

---

## 3. The market

An account with the program `compute`. It begins with its terms, which never change:

| | |
|---|---|
| `asset` | what is paid in |
| `checkers` | the account whose members judge |
| `takeMs`, `tossMs`, `openMs`, `showMs`, `windowMs`, `verdictMs` | how long each step has; none is 0 |
| `bondBps` | of the escrow, what an executor locks who never lost a bond; each lost one adds 5,000 |
| `missBps` | of a bond or a stake, what it costs not to be there; at most 10,000 |
| `checkPayBps` | of the most a job can cost, the pay for one check |
| `judgeFee` | what the judges get from each who was wrong |
| `finderBps` | of a lost bond, once the judges have theirs, what goes to who found it; at most 10,000 |
| `challengeBondBps` | of the escrow, what a challenge costs; **at least 10,000** |
| `maxSlashes` | who has lost so many bonds is barred; at least 1 |

Rows: `exec/<id>` what somebody offers and is known for, `kem/<id>` the ML-KEM-768 key to which their boxes are sealed, `peer/<slot>` and `peers` the list of those who check, without gaps, `buyer/<id>` how many jobs they have asked for, and `job/<job id>` until it ends. The codecs are those of `crates/contracts/compute/src/lib.rs`.

**A job is named by where it stands:** `SHA-256("chronolog-ledger/compute/job/v1" || market || buyer || be_u64(number))`, where `number` counts this buyer's jobs. No name comes twice, so an old verdict never meets a new job, though the request be the same. The judges' note lies in their account under `note/result/<Base64 of the job id>`.

| Hash | Of |
|---|---|
| `chronolog-ledger/compute/coin/v1\0` | the coin, 32 bytes |
| `chronolog-ledger/compute/draw/v1\0` | job, coin, the claim's hash |
| `chronolog-ledger/compute/said/v1\0` | job, who, the 40 bytes, the output's hash (of a peer: zeros), 32 random bytes |

### 3.1 Wishes

| Wish | Who | Refused with |
|---|---|---|
| `offer { executor, kemKey, deposit, longestMs, leastPrice, checks }` | executor. A judge publishes their key with `longestMs: 0` | 2, 3, 5, 7: leaves the list while a check is open |
| `withdraw { executor, amount }` | executor | 2, 3, 4, 6 |
| `ask { buyer, number, request, work, sealed, executor, maxUnits, price, escrow, deadlineMs, lateMs, lateBps, chanceBps, peers, coinHash, wait }` | buyer | 2, 3, 4, 5, 6, 10, 11, 12 |
| `refuse { jobId, reason }` | executor, within `takeMs`. All goes back, and it is no fault | 3, 4, 7, 9 |
| `claim { jobId, said }` | executor, before the deadline | 3, 4, 7, 9 |
| `toss { jobId, secret }` | whoever has the coin | 2, 4, 7, 9 |
| `open { jobId, party, opening }` | buyer or executor. Only the executor's counts as the opening for those drawn. Judges can use either | 3, 4 |
| `report { jobId, peer, said }` | a drawn peer, who has as long as the executor had | 3, 4, 7, 9 |
| `show { jobId, party, result, units, nonce, output, delivered }` | the executor with `output`, a peer with `delivered` | 2, 3, 4, 7, 8, 9, 10 |
| `missing { jobId }` | buyer, once | 3, 4, 7, 9 |
| `challenge { jobId, challenger }` | anybody but the executor, where nobody who was drawn has shown anything | 3, 4, 7, 9 |
| `settle { jobId }` | anybody | 1, 4, 8 |

Fields are in canonical order, by length and then by bytes, after `kind`, so no field may come before that word. In `toss` the coin itself is `secret`.

1 not named, 2 malformed, 3 not authorized, 4 not found, 5 barred, 6 not enough bond, 7 wrong state, 8 too early, 9 too late, 10 the bill, 11 not offered, 12 out of turn.

`sealed` says whether those who are drawn need an opening. For a public input none is due, and the executor can't lose a bond for it. An executor sees from the request whether `sealed` is true, and refuses an ask where it isn't.

---

## 4. The sums

Whole numbers. **A price is for 10^9 units**, rounded up. No sum of a job is above 2^120, so that all of them together have room.

- **Bill:** units times price, never more than the escrow. What is left goes back. Later than `lateMs` after the ask, `lateBps` of the pay go back too.
- **Bond** of the executor for a job: the share of the escrow, and at least `judgeFee`. It is locked for this job alone, so many jobs at once never share one.
- **Stake** of a drawn peer: the pay for a check and `judgeFee`.
- **Bond** of a challenger: the share of the escrow, and at least `judgeFee`.

### 4.1 How it ends

| The job | Escrow | Executor's bond | Peers, or challenger |
|---|---|---|---|
| nobody claimed it in time | to the buyer | `missBps` to the buyer, the rest free; `missed + 1` | the pay for checks back to the buyer |
| shown, and nobody objects | the bill to the executor, the rest to the buyer | free; `completed + 1` | no toss: pay for checks to the executor. Nobody drawn: to the buyer |
| all who were drawn show the same, and got the output | the same | free; `checked + 1` besides | each its pay and stake |
| no opening for those drawn, or not shown | to the buyer | lost to the buyer; `slashes + 1` | who did their part: pay and stake |
| judges: as was claimed | as if agreed | free; `completed + 1`, `checked + 1` | who differed loses stake or bond: `judgeFee` to the judges, the rest to the executor |
| judges: something else | to the buyer | lost: `judgeFee` to the judges, of the rest `finderBps` to the peers who were right, or to the challenger, and what is left to the buyer; `slashes + 1` | who was right: pay, stake, and that part. Who wasn't loses the stake |
| judges say nothing for `verdictMs` | to the buyer | free, no fault | peers who showed something: pay and stake. A challenger's bond: to the executor |

- A drawn peer who doesn't report or show loses `missBps` of the stake to the buyer, and its pay goes back.
- Who said `ee` has the stake back and no pay. That goes to the judges, who did the work; if they said nothing, to the buyer.
- Of a stake that is lost, the part as large as the pay goes to the executor if the claim was right, else to the buyer.
- Pay for a place that nobody was drawn for stays with the job and goes back to the buyer when it ends.
- A note that isn't 40 bytes long is no note.

**Whoever settles has to name the judges' note** where it is for them to decide, whether it is there or not (else 1). So nobody can leave a verdict out.

**Why silence ends so.** If silence paid the executor, whoever keeps the judges quiet would be paid for anything. Nobody earns from the escrow by silence, and judges earn only by speaking. A buyer can't use it either, since a challenge costs at least the escrow. With `wait: 1` the executor bears that risk, and can refuse the ask. So an honest executor can lose the pay of a job in one case, a liar *and* sleeping judges, and never a bond.

---

## 5. What makes cheating a loss

A job pays 100 and costs 60 to run; a check pays 100, `judgeFee` is 200, the executor's bond 800, `finderBps` 2,500 (calculated, not measured).

| A drawn peer | If the claim is right | If it is wrong |
|---|---|---|
| runs it and says what came out | +40 | +190 |
| says something without running | −300 | −300 |
| doesn't answer | −30 | −30 |

Making something up pays less than working where `bond > (cost − pay · s) / s`. Here `s` is how often somebody finds out: the chance, times the share of drawn peers who are honest and awake, times how often the buyer tosses. With 0.72 for the second and 1 for the third, a chance of 25 % needs a bond over 233, 10 % over 733, 2 % over 4,067. This reckons with what one saves by not computing. Where a wrong answer is worth more than the job, chance and bond have to follow that.

---

## 6. What is proved, and what isn't

**In Lean, over the Rust itself** (`crates/contracts/compute_sla/proof/ComputeSlaProof.lean`). `compute_sla` decides what follows what (`next`, `stage`), who is checked (`draw`) and who gets what (`end`), and the contract reads rows, asks who speaks, calls these and pays.

| Law | |
|---|---|
| `bill_says`, `bill_less`, `late_says`, `bond_says`, `slash_says`, `miss_says`, `lock_says`, `withdraw_says` | each sum is the plain formula, for any numbers |
| `reputation_says`, `known_le`, `known_worse`, `ratchet_says` | what somebody is known for; a lost bond never makes it better, and the next one larger |
| `draw_says` | of 10,000 remainders just `chanceBps` are drawn, and the place lies in the list |
| `next_once` | nothing leads out of an ended job, and a claim is taken once |
| `end_keeps` | nothing is made or lost |
| `end_wrong` | judges found something else: the executor gets nothing, and the bond is gone |
| `end_honest` | they found what was claimed: the bill less lateness, and the bond is free |
| `end_silent`, `end_buyer` | silence earns nothing of the escrow, and a buyer who counts on it has no more than if they had paid |
| `end_checker`, `end_lazy` | who shows what the judges find has pay and stake, whatever the others say; who shows anything else has neither |
| `end_comes` | from a time on that follows from its row, every job can end |
| `cheat_says` | the inequality of §5, for any number of jobs side by side |

**In TLA** (`formal/tla/ComputeMarket.tla`), for what goes over several jobs and entries, while anybody lies, sleeps or works together and the judges tell the truth or nothing: bonds hold just the locks of the open jobs; who works is paid unless the judges sleep, and loses no bond; a drawn peer who did their part loses nothing; no verdict meets another job; the draw is open until the claim is final, and the claim until all reports are; every job ends. Each of eight variants leaves one rule out and must fail: a job named by its request, a settlement that need not name the note, silence that pays, a challenge for less than the escrow, a coin before the claim, a claim shown before the reports, no loss for a missing opening, and peers who don't look at the output. The model has one or two jobs and one or two peers.

**Tested, not proved:** that the contract's rows, hashes and payments are what these functions are told (`crates/contracts/compute/src/tests.rs`).

**Not covered:** judges who lie together in such number as their account needs; friends of the executor among those drawn; whoever passes on what they read.

---

## 7. Where each ability of the old market went

| Before | Now |
|---|---|
| tier 1, paid on a proof's receipt that the arbitrator signed | the judges look at the proof and record the 40 bytes, with `wait: 1` |
| tier 2, paid on an enclave's attestation that the arbitrator signed | the same, if the judges take it. Such evidence is signed with classical cryptography, which stays outside the ledger as before |
| tier 3, a bond and a window | `wait: 0` |
| the arbitrator's verdict | the note of the `checkers` account. An account of one is the old arbitrator |
| silence of the arbitrator pays the provider | silence pays nobody from the escrow (§4.1) |
| `refundExpired`, `finalize`, `resolveDispute` | `settle`, the one end |
| fingerprint audits | an auditor asks like anybody, and a wrong answer is a lost bond. For calls of a model, which don't repeat to the byte, there is **nothing** now |
| suspension after failed audits | `maxSlashes` |
| `tokensUsed`, `totalTokensServed` | units of fuel. The total can be added up from the log |
| digests of model and prompt in the job | the request names the program and its input |
| sealed prompts outside the contract | the executor's key is in the market, and the box is a content that the ask declares |
| a provider's record shown to other logs | `exec/<id>`, as before (Chronolog's `docs/SHOWN.md`) |

A task that isn't a run but that somebody can judge is an `ask` with `wait: 1`, in a market whose judges record the delivery they accept. `jobs` and the agent's subtasks (Spec 22) stay as they are.
