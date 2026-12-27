# An example: a fund that others trade for

Somebody hands in a strategy, and it trades with a fund's money. The fund's law bounds what it may do, and only a strategy that is proved to keep the law can ever trade. **The law and its prices are made up**: it buys corn for at most 10 and sells it for at least 12. Nothing in the ledger, its kit or the proof checker knows of this fund. An application with a law of its own is built in the same way ([docs/RATTLE.md](../../docs/RATTLE.md)).

| | |
| --- | --- |
| `fund.ts` | What people can do with a fund: begin one, trade with it, take money out, change its strategy, and with it the laws |
| [`crates/examples/fund`](../../crates/examples/fund/src/lib.rs) | The owner's part, which stands around every strategy. It lies there because a module's hash depends on where in the build it is |
| [`crates/examples/fund_exit`](../../crates/examples/fund_exit/src/lib.rs) | The way out, once a strategy is convicted: all but the trading |
| `proved/` | The law in one file, two strategies with their proofs, and what the checker says of them. `build.sh` makes it again |
| `strategies.ts` | Reads them |
| `fund.test.ts`, `fund-log.test.ts` | The fund on a ledger in memory, and on one that four members order |
| `law-check.test.ts` | What a member does before letting a strategy in, with the real checker |

The law itself and the strategies are written in Rattle, in [`chronolog/strategy`](https://github.com/werg/chronolog-rattle/tree/main/chronolog/strategy) of our fork.
