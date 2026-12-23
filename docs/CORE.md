# The base on one page

Status: proposal of 2026-12-23, for discussion. Mostly reasoned: what is proved says so, and nothing here is built. Where a spec says otherwise, the spec holds until this is agreed.

**Six ideas, and each knows as little as possible of the others.** Everything else is a program on top. If something can't be said with these six, either an idea is missing or something is entangled.

| Idea | What it is | What it knows nothing of |
|---|---|---|
| **Entry** | what somebody signed, or proved they may do without giving a name, with a time and the topics it touches | whether it counts, or what comes of it |
| **Topic** | a history of entries, the rows they made, and whom it lets in: its *writers*, who may take a place in it, and its *readers*, who may open it | what the rows mean, who decides the order |
| **Program** | from what its topic shows it to an answer, the same on every device. It writes nothing and calls nothing | clocks, the network, who votes, what is final, and all it is not shown |
| **Law** | a sentence about a topic that holds whatever programs answer. Its owner proves it once | what is in the rows today, who wrote the programs |
| **Vote** | a member's signature under "this history of this topic gives this root" | what the rows are for |
| **Path** | shows that a row stands under a root | why anybody believes the root |

**The kernel does three things:**

1. *It gives places.* An entry counts once, and takes a place in a topic only if it comes from one of the topic's writers.
2. *It shows each topic's program what it may see,* and nothing else. That includes rows of other topics which the entry brings along, each with its path and a vote this topic accepts. Whose votes, how many and how old they may be is a setting of the topic that relies on them.
3. *It carries out acts:* move an amount, set a row of the topic's own, add to another topic.

**Entries and answers are made of the same acts.** Either all of an entry's acts are carried out or none.

- *Amounts only move,* because there is an act "move" and none for "make", except in a currency's own topic. So no program can make money, whatever it answers, and nobody has to prove that it doesn't. A hidden amount is a second form of the same act, with its proof.
- *Acts touch only topics that the entry names.*
- *Each topic is asked once for an entry, in the order the signer wrote into it,* and is shown everything asked of it by then. It answers what it gives and **what it must have got by the end**. If that hasn't come, nothing of the entry is carried out.
- *Nothing can be asked of a topic that has answered already.* A plain gift to it is allowed, or somebody who brings two sides together couldn't be paid. So the work has a bound, and no program is called back into halfway through.
- *A topic may give what it only gets in the same entry.* So a matcher needs no money of its own.

**What is proved of this** (Lean, in the Namlu session's trial of 2026-12-23, about programs as functions, *not about the kernel*), for any topics whatever they answer:

- Of every asset there is as much as before.
- Whoever neither signs nor is named never has less.
- What a topic ends with is at least what follows from its own answer. So its owner can prove things about it without knowing the others.
- Two neighbours in the order that give each other nothing can change places, and the acts are the same. Between two that deal with each other the order matters, so the signer writes it down.

**What that rests on:** a program really is a function of what it is asked. So it is WebAssembly without imports, with a new instance for each question, and what it is shown comes in a fixed order.

**What it can't say:** "buy wherever it's cheapest at this moment" as a standing order, where prices are computed and don't lie in rows. Whoever signs has to choose the place.

**What others act on has a topic of its own. What only its holder moves is a row, and its kind says how it may move.** A ticket that may be passed on once is a row that says "passed on: 0". Its kind's program never changes, so asking it makes nobody wait.

**Without a name.** The hidden proof stands where the signature would, and is made for this one entry, so nobody can take it along. It gives a *mark*: the same for one person and one question, and linked to nothing else. "Only once" is then a row with that mark. Only a fixed few questions can be answered hidden, each with a circuit of its own: today a right, a message and a total. A program of one's own can't, since that would take the general prover we don't build.

## Whom a topic lets in

```text
{ key, until, may: pay (which currency, how much a day, to whom) | act | change this list (alone: waits, two at once: now) | open }
```

One kind of row for writers and readers. A reader's row also holds the topic's key, sealed to them. A group is a topic whose key is itself a reader elsewhere. On a sealed page the host is no reader.

**A reader is not a writer in three ways, and no design gets round them:**

1. A writer is judged when the entry comes. Nobody judges a reader: whoever has the key reads.
2. So taking a reader off works only for what is written afterwards, and only with a new key. `until` alone keeps nobody out, and an interface must not say it does.
3. A new reader needs somebody who has the key. If a new device is to get in while everybody else is away, the key was sealed beforehand to something it can reach.

*Not said by this row:* a key held in parts by helpers, and which web page may ask for which key.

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
| A message, a receipt, a right from another log, a bridge, a checkpoint | a vote and a path to a row |
| A question about such a row ("at least 5", "one group in common") | a program. The time it asks about is given to it, since it knows no clock |

## Is a person's account a resource like any other?

**Yes, and that saves most.** Devices, permissions and helpers are three tables with rules of their own today (Specs 13 and 15). They become the one kind of row above.

- *A helper* is a writer who may only change the list. *A subscription* is a writer who may pay itself ten a month. *A lost phone* is a writer taken off.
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
5. Spec 17's laws about what a program reads, may write, or does in two runs go away as notions of their own if a topic only shows what may be used and only takes an answer. *In trial, and going well.* Whoever submits a topic with a program of its own that holds something of others still owes a proof. A market can state its laws for every topic that strangers bring in, and prove once from them that everybody can leave with no less than they had.

## Before anything is built

1. A hostile writer in the model: is one more exchange always enough?
2. Write the stock account as a program and measure an everyday payment against today's. If it is slower or larger, this falls.
3. Go through Spec 13 act by act and show where each ability went. **Nothing may be lost.**
4. Say each spec in these six words. What cannot be said so goes on the list above.
