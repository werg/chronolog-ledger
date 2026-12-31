# What an entry and a replica cost

Measured on 28 December 2026 on an Intel Core i7-1360P (4 fast cores, 8 slow ones, 16 threads) with Node 24.24.0. Other work ran at the same time, so every table gives the load. Times are CPU time unless something else is said. The fastest run says most about the code; the median also holds the slow cores and the shared caches. Nothing here is a promise or a rule.

## The rules by themselves

`node --import tsx bench/rust-kernel.ts`: the ledger's rules, book and contracts on a state in its own memory, signatures and witness included. *Bound* is what the entry counts by its bytes alone ([Spec 03 §2.2](03-RESOURCES-AND-AUTHORITY.md)), *used* is what the runner counted. Both are fuel of 10,000 instructions. 100 runs a row.

| Entry | Fastest | 10th percentile | Median | Bound | Used | Payload | Load |
| :-- | --: | --: | --: | --: | --: | --: | --: |
| plain payment | 1.25 ms | 1.34 ms | 1.96 ms | 2,093 | 1,026 | 3,935 B | 5 |
| taking from 4 lots at once (measured prior to `terms` migration; re-run `pnpm bench:rust-kernel`) | 1.37 ms | 1.45 ms | 2.08 ms | 5,148 | 1,782 | 4,731 B | 5 |
| payment out of an account of several (`account.wasm`) | 1.54 ms | 1.59 ms | 1.76 ms | 3,858 | 1,372 | 7,545 B | 5 |
| swap in a pool (`market.wasm`) | 1.34 ms | 1.38 ms | 1.55 ms | 4,280 | 1,556 | 4,477 B | 5 |

*Used* is higher for a payment than when the ledger was one module (217), and so is *bound* (1,091): since then evidence is paid by the byte, at 125 instructions, and most of an entry's fuel is that. It is a price and not time. The single module, measured on this machine a few hours earlier, took at its fastest 1.42 to 1.47 ms for the plain payment, 1.59 to 1.69 ms for the 4 rows, 2.11 to 2.21 ms for the account and 1.83 to 1.90 ms for the swap.

## One entry on a device

`pnpm bench:fold`, 200 entries a row. *Rules* is as above. *Replica* is all that a device does for an entry it writes: signing it, running the programs over the state it keeps, and storing that. *Pay* is a plain payment, each from another account. *Lock* puts money in escrow: an account begins, whose contract runs.

| Entry | | Accounts | Fastest | 10th percentile | Median | Load |
| :-- | :-- | --: | --: | --: | --: | --: |
| pay | rules | 500 | 0.8 ms | 0.9 ms | 1.8 ms | 2 |
| pay | replica | 500 | 4.1 ms | 5.5 ms | 8.1 ms | 2 |
| lock | rules | 500 | 1.0 ms | 1.1 ms | 1.4 ms | 2 |
| lock | replica | 500 | 4.1 ms | 5.4 ms | 8.3 ms | 2 |
| pay | rules | 20,000 | 2.6 ms | 2.7 ms | 3.0 ms | 2 |
| pay | replica | 20,000 | 3.9 ms | 5.2 ms | 8.3 ms | 2 |
| lock | rules | 20,000 | 2.8 ms | 2.9 ms | 2.9 ms | 2 |
| lock | replica | 20,000 | 4.2 ms | 4.8 ms | 7.1 ms | 2 |

A device takes about as long with 20,000 accounts as with 500: an entry reads and writes only its own topics, and the tree over them has a bounded depth. *Rules* is dearer there because the suites' world makes a witness for each step.

## Members that agree

`pnpm bench:transfers --members 1,4 --accounts 500 --delay 0 --rate 5,0 --count 150`: every member in a thread of its own on one machine, and one replica more that only reads. *Final* is when a payment lies in a settled batch on the member it was entered at, in wall-clock time from when it was due.

| Members | Offered | Final | Shown at once (median) | Final (median / 95%) | In a batch | CPU a payment, member | CPU a payment, reader | Load |
| --: | --: | --: | --: | --: | --: | --: | --: | --: |
| 1 | 5/s | 5.0/s | 6 ms | 136 / 248 ms | 1.3 | 15 ms | 9 ms | 2–3 |
| 1 | as many as it takes | 114.5/s | 6 ms | 158 / 252 ms | 25.0 | 8 ms | 4 ms | 2 |
| 4 | 5/s | 5.0/s | 7 ms | 164 / 279 ms | 1.3 | 34 ms | 19 ms | 1–2 |
| 4 | as many as they take | 81.6/s | 10 ms | 210 / 380 ms | 18.8 | 10 ms | 9 ms | 2 |

The day before, with one module and Chronolog 0.11.0, one member settled 47 a second and four settled 30. The machine was busier then and Chronolog was another version, so this doesn't show what the layers alone changed.

Larger batches make a payment cheaper for everybody, since a batch is signed once and a payment is run again in the order its batch settles.

## What the rules count, and what the runner takes

[Spec 11 §5](11-BATCH-PROGRAMS.md) has the dearest transactions that `conformance/work.test.ts` makes up, in fuel. The rules' prices are in [Spec 03 §2.2](03-RESOURCES-AND-AUTHORITY.md).
