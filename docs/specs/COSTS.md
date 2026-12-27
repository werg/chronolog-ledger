# What an entry and a replica cost

Measured on 27 December 2026 on an Intel Core i7-1360P (4 fast cores, 8 slow ones, 16 threads) with Node 24.24.0. Other work ran at the same time, so every table gives the load. Times are CPU time unless something else is said. The fastest run says most about the code; the median also holds the slow cores and the shared caches. Nothing here is a promise or a rule.

## The rules by themselves

`node --import tsx bench/rust-kernel.ts`: the ledger's program on a state in its own memory, signatures and witness included. *Bound* is what the entry counts by its bytes alone ([Spec 03 §2.2](03-RESOURCES-AND-AUTHORITY.md)), *used* is what the runner counted. Both are fuel of 10,000 instructions. 100 runs a row.

| Entry | Fastest | 10th percentile | Median | Bound | Used | Payload | Load |
| :-- | --: | --: | --: | --: | --: | --: | --: |
| plain payment | 1.49 ms | 1.76 ms | 2.19 ms | 1,091 | 217 | 3,936 B | 5.6 |
| taking from 4 rows at once | 1.82 ms | 1.90 ms | 2.37 ms | 1,971 | 368 | 4,732 B | 5.6 |
| payment out of an account of several (`account.wasm`) | 2.27 ms | 2.43 ms | 2.74 ms | 17,505 | 6,246 | 7,547 B | 5.6 |
| swap in a pool (`market.wasm`) | 2.00 ms | 2.14 ms | 2.62 ms | 17,192 | 5,479 | 4,484 B | 5.3–5.6 |

## One entry on a device

`pnpm bench:fold`, 200 entries a row. *Rules* is as above. *Replica* is all that a device does for an entry it writes: signing it, running the program over the state it keeps, and storing that. *Pay* is a plain payment, each from another account. *Lock* puts money in escrow: an account begins, whose contract runs.

| Entry | | Accounts | Fastest | 10th percentile | Median | Load |
| :-- | :-- | --: | --: | --: | --: | --: |
| pay | rules | 500 | 1.8 ms | 1.9 ms | 2.3 ms | 2 |
| pay | replica | 500 | 4.1 ms | 5.3 ms | 8.0 ms | 2 |
| lock | rules | 500 | 2.7 ms | 3.0 ms | 3.7 ms | 2 |
| lock | replica | 500 | 6.6 ms | 7.4 ms | 10.6 ms | 2 |
| pay | rules | 20,000 | 3.1 ms | 3.5 ms | 4.3 ms | 6 |
| pay | replica | 20,000 | 3.3 ms | 4.4 ms | 6.9 ms | 6 |
| lock | rules | 20,000 | 3.7 ms | 4.1 ms | 4.9 ms | 6 |
| lock | replica | 20,000 | 4.7 ms | 6.2 ms | 8.8 ms | 6 |

A device takes about as long with 20,000 accounts as with 500: an entry reads and writes only its own topics, and the tree over them has a bounded depth. *Rules* is dearer there because the suites' world makes a witness for each step.

## Members that agree

`pnpm bench:transfers --members 1,4 --accounts 500 --delay 0 --rate 5,0 --count 150`: every member in a thread of its own on one machine, and one replica more that only reads. *Final* is when a payment lies in a settled batch on the member it was entered at, in wall-clock time from when it was due.

| Members | Offered | Final | Shown at once (median) | Final (median / 95%) | In a batch | CPU a payment, member | CPU a payment, reader | Load |
| --: | --: | --: | --: | --: | --: | --: | --: | --: |
| 1 | 5/s | 5.0/s | 9 ms | 145 / 253 ms | 1.3 | 29 ms | 19 ms | 2–3 |
| 1 | as many as it takes | 47.3/s | 15 ms | 164 / 264 ms | 11.5 | 21 ms | 13 ms | 3 |
| 4 | 5/s | 5.0/s | 14 ms | 174 / 301 ms | 1.3 | 64 ms | 43 ms | 5–6 |
| 4 | as many as they take | 30.1/s | 20 ms | 513 / 1,186 ms | 9.4 | 25 ms | 18 ms | 6–7 |

Larger batches make a payment cheaper for everybody, since a batch is signed once and a payment is run again in the order its batch settles.

## What the rules count, and what the runner takes

[Spec 11 §5](11-BATCH-PROGRAMS.md) has the dearest transactions that `conformance/work.test.ts` makes up, in fuel. The rules' prices are in [Spec 03 §2.2](03-RESOURCES-AND-AUTHORITY.md).
