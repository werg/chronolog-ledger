# The base on one page

Status: proposal of 2026-12-23, for discussion. Reasoned, not modelled, and nothing here is built. Where a spec says otherwise, the spec holds until this is agreed.

**Six ideas, and each knows as little as possible of the others.** Everything else is a program on top. If something can't be said with these six, either an idea is missing or something is entangled.

| Idea | What it is | What it knows nothing of |
|---|---|---|
| **Entry** | what somebody signed, with a time and the topics it touches | whether it counts, or what comes of it |
| **Topic** | a history of entries, the rows they made, and who may take a place in it: its *writers* | what the rows mean, who decides the order |
| **Program** | from what its topic shows it to an answer, the same on every device. It writes nothing and calls nothing | clocks, the network, who votes, what is final, and all it is not shown |
| **Law** | a sentence about a topic that holds whatever programs answer. Its owner proves it once | what is in the rows today, who wrote the programs |
| **Vote** | a member's signature under "this history of this topic gives this root" | what the rows are for |
| **Path** | shows that a row stands under a root | why anybody believes the root |

**The kernel does three things:**

1. *It gives places.* An entry counts once, and takes a place in a topic only if one of the topic's writers signed it.
2. *It shows each topic's program what it may see,* and nothing else.
3. *It carries out acts:* move an amount, set a row of the topic's own, add to another topic.

**Entries and answers are made of the same acts.** Either all of an entry's acts are carried out or none.

- *Amounts only move,* because there is an act "move" and none for "make", except in a currency's own topic. So no program can make money, whatever it answers, and nobody has to prove that it doesn't. A hidden amount is a second form of the same act, with its proof.
- *Acts touch only topics that the entry names.*
- *Each topic is asked once for an entry, with the total of what happens to it.* If an answer adds an act for a topic that was asked already, the entry is refused. So the work has a bound, and no program is called back into halfway through.

**What others act on has a topic of its own. What only its holder moves is a row, and its kind says how it may move.** A ticket that may be passed on once is a row that says "passed on: 0". Its kind's program never changes, so asking it makes nobody wait.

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
- **Whoever I make a writer takes places in my history.** How far can that hold me up?
  - *A silent one not at all.* An entry takes a place when it is there. Nobody reserves one.
  - *Two at the same moment* cost one more exchange of votes, as with two phones.
  - *Many entries by one:* each writer has a limit on work, of the same kind as its limit on money. Beyond it, its entries get no place.
  - *Two different entries under one number* prove themselves. That writer gets no further place until I name it again.
- So an agent with an allowance is a writer. For people I don't name there is the standing offer, a topic apart from mine. That is the whole difference between the two.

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
2. An object can lie with a holder *and* have a guard program. It should be a topic or a row, by the sentence above.
3. A vault's own check knows eight kinds of facts (Spec 07 §8.2), because it knows what a person is. With writers it would need balance, writers, program, and what was carried out or sent.
4. The guards against "twice" are three and a bit (Spec 15 §2). Whether a place in a history can be the guard for a signature too, so that running numbers go, is *not thought through*: an entry carried inside another one has no place of its own.

5. Spec 17's laws about what a program reads, may write, or does in two runs go away as notions of their own if a topic only shows what may be used and only takes an answer. *In trial.* Whoever submits a topic with a program of its own that holds something of others still owes a proof.

## Before anything is built

1. A hostile writer in the model: is one more exchange always enough?
2. Write the stock account as a program and measure an everyday payment against today's. If it is slower or larger, this falls.
3. Go through Spec 13 act by act and show where each ability went. **Nothing may be lost.**
4. Say each spec in these six words. What cannot be said so goes on the list above.
