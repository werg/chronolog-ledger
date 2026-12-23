# The base on one page

Status: proposal of 2026-12-23, for discussion. Nothing here is built. Where a spec says otherwise, the spec holds until this is agreed.

**Six ideas, and each knows as little as possible of the others.** Everything else is a program on top. If something can't be said with these six, either an idea is missing or something is entangled.

| Idea | What it is | What it knows nothing of |
|---|---|---|
| **Entry** | what somebody signed, with a time and the topics it touches | whether it counts, or what comes of it |
| **Topic** | a history of entries, the rows they made, and who may take a place in it: its *writers* | what the rows mean, who decides the order |
| **Program** | from rows and an entry to new rows, the same on every device | clocks, the network, who votes, what is final |
| **Law** | a sentence about every program that uses a thing, checked before the program ever runs | what is in the rows today, who wrote the program |
| **Vote** | a member's signature under "this history of this topic gives this root" | what the rows are for |
| **Path** | shows that a row stands under a root | why anybody believes the root |

**The kernel does three things and cannot be told not to:**

1. *Only a topic's own program changes its rows.* Others can only add to it.
2. *Amounts only move.* None arises or vanishes, except by the program of the currency itself.
3. *An entry counts once, and takes a place only if one of the topic's writers signed it.*

## What the rest is made of

| Thing | Made of |
|---|---|
| A person's account | a topic with the *stock account program* and its settings |
| A device, a card, a permission, an agent's allowance, a helper | a **writer** of that topic, with what it may do |
| A contract, a pot, a treasury, a vote among people | a topic with a program |
| A currency | a topic with its supply and its laws. "Nobody can freeze it" is one of them |
| A standing offer | a topic of mine with my rule and what I put in |
| Changing the rules, recovery | a program's act that waits, and can be stopped |
| Being a member, being present | writers of the log's own topic, with a time at which it runs out |
| A message, a bridge, a checkpoint | a vote and a path |

## Is a person's account a resource like any other?

**Yes, and that saves most.** Devices, permissions and helpers are three tables with rules of their own today (Specs 13 and 15). They become one kind of row:

```text
writer = { key, until, may: pay (which currency, how much a day, to whom) | act | change writers (alone: waits, two at once: now) }
```

- *A helper* is a writer who may only change writers. *A subscription* is a writer who may pay itself ten a month. *A lost phone* is a writer taken off.
- **Whoever I make a writer can take places in my history,** and so make me wait. For strangers there is the standing offer, a topic apart from mine. That is the whole difference between the two.

**What speaks against it, and the answer:**

| Worry | Answer |
|---|---|
| The everyday payment must stay as small and fast as now | The stock program is part of the kernel's module. An account that names no program has it. So a payment has the same bytes and does the same work. That the fast way and the program agree is one theorem |
| Nobody should need a proof to set a daily limit | A limit is a setting. Only somebody who brings a program of their own needs a proof |
| Somebody brings a bad program and locks themselves out | One law for programs of persons' accounts: *the owner can always go back to the stock program*, after the usual wait |
| A bridge promises that a balance falls only with its owner's signature | It keeps that promise for accounts with the stock program, which it knows by its hash. For others it promises what it does for contracts, and the client says so |
| Hidden balances | The stock program checks the proof as today. **What a program of one's own may do with hidden amounts is open** |

## Where it is entangled today

1. Devices, permissions and helpers, as above.
2. An object can lie with a holder *and* have a guard program. Simpler: **what has rules of its own is a topic, and everything else is a row of its holder.**
3. A vault's own check knows eight kinds of facts (Spec 07 §8.2), because it knows what a person is. With writers it would need balance, writers, program, and what was carried out or sent.
4. The guards against "twice" are three and a bit (Spec 15 §2). Whether a place in a history can be the guard for a signature too, so that running numbers go, is *not thought through*: an entry carried inside another one has no place of its own.

## Before anything is built

1. Write the stock account as a program and measure an everyday payment against today's. If it is slower or larger, this falls.
2. Go through Spec 13 act by act and show where each ability went. **Nothing may be lost.**
3. Say each spec in these six words. What cannot be said so goes on the list above.
