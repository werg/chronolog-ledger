# A fund that many pay into, with a limit to each strategy's loss

**An unfinished example.** What decides is written in Rust (`src/lib.rs`) and its laws are proved about that very source (`proof/`, `scripts/contracts.sh prove`). There is no contract around it, so nothing can be put on a ledger. For a fund that runs, with one owner and a strategy that is proved, see [examples/fund](../../../examples/fund/README.md).

It is the same form as every pool (`crates/contracts/pool`, whose `Pools.lean` it uses), with purses, price lists, pledges, spending by plan and mandates on top. What it rests on besides: that Charon and Aeneas translate the Rust rightly, and the compiler. The design was decided on 23 December 2026.

## The design

People pay into a fund. Whoever qualifies submits a trading strategy, which gets some of the money for a time, may buy approved assets alone, and in the end all of it is back in the fund's own asset. 

**A mandate is an ordinary pool with a topic of its own, and its shares belong to the fund.** The strategy proposes trades and never owns anything.

- *It has a list of approved assets and one number, `risk`.* **A share is never more than `risk` below the most it was worth at any time before, by the mandate's own list.** A trade that takes something else, or breaks that, doesn't go through (`within_trade`, `within_says`). Whoever leaves in the middle takes their part of the loss along (`within_leave`).
  - *If the list counts only ku,* each share has on every day at least what it began with, less `risk`, in ku. So a strategy never has more than `risk` ku a share in other assets at a time, and needs nobody's price (`so_many_ku`).
  - *If the list gives an asset a price,* that is the word of whoever made the mandate. People can read it, and the law doesn't protect them when the market leaves it.
- *So a strategy may be written in any language and needs no proof.*
- *The mandate answers for itself,* so it can buy from an offer whose seller is asleep.
- **It counts every trade itself,** in its own topic. So "nobody's share changes when others join or leave" holds without a "but": nothing can have come back that nobody has named. *What that costs:* the trades of one mandate come one after the other.

**What a strategy still can: deal with a friend at bad prices,** until the number is reached. No program can tell that from a bad trade. So this number, times what the mandate holds, is what a dishonest strategy may take, and the fund sets it. A deposit of the trader's own that pays for losses first turns it into their own risk.

**The fund's own program** looks after what goes beyond one mandate, by checks on the real state: who qualifies (a badge, a deposit, or a record of earlier rounds, which stands in the log), which assets are approved, and how much one strategy and one asset may have. *Who gets a mandate:* the members say yes to a plan, or a program chooses. That program is a strategy itself, whose list holds shares of other mandates, each counted at what is proved of it at least (`a_share_counts`). For that a list can name "a share of any mandate with these settings" and not only single assets. (Reasoned.)

**Anybody can leave at any time,** also in the middle of a round. They get their part of all that the fund has, shares of the mandates among it, and can take their part out there too. Nobody has to name a price for that. *The fund itself has no list:* a step goes through only if there is no less of every asset for each share. From that line follow this rule and the next.

**Joining with ku alone is for the time between two rounds.** Then everything is in ku, and what a share is worth is a division. In the middle of a round somebody could join at an old price and take from the others. Whoever brings at least their part of everything the fund has can join at any time (`can_join`).

**"Back in ku by day 30" can be promised only in part:**

- *Sure:* from that day the strategy can't trade, and anybody may enter the sale of what is left, for instance at a price that falls hour by hour. Nothing runs by itself, so somebody has to have a reason to do it, and the falling price gives them one.
- *Not sure:* that somebody buys, and at which price. An approved asset is therefore one with a market, and the fund says what happens if nobody comes: it keeps the asset, or hands it out to its members in kind.

*What went:* mandates as rows with a lowest and a highest price, as this page had them before, and with them the only place where somebody states conditions for another's row. The fund couldn't see what came back from such rows.

## What is proved

| In | |
|---|---|
| `Mandates.lean` | the laws of the model: `within_trade`, `within_leave`, `so_many_ku`, `a_share_counts`, `goes_home`, `time_to_leave` |
| `PoolProof.lean` | that the Rust keeps to it, for whatever terms somebody submits |
| `Promise.lean` | the promise word for word, for whoever checks |
