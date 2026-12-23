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

1. *It gives places.* An entry counts once, and takes a place in a topic only if it comes from one of the topic's writers, or does the one thing that somebody else was named for.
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

- Whoever signs loses at most what the entry says they give, and gets at least what it says they want. The kernel checks that in the same list as what the topics must have got.
- Whoever gives nothing of an asset away ends with at least what it was shown. So a vote for a deposit is safe if the deposit is kept. **The rule for authors: count what stays, not what arrives.** A program that hands the deposit back in the same answer can be fooled by friends who lend it in a circle.

**What that rests on:** a program really is a function of what it is asked. So it is a WebAssembly module, from any language, with these conditions (reasoned, not tested):

- no imports, and a new instance for each question;
- what it is shown comes in a fixed order;
- its work, the depth of its calls and its memory are counted, with the same limits on every device;
- no instruction whose result may differ between devices;
- whoever asks it copes with any answer, and with none.

**What it can't say:** "buy wherever it's cheapest at this moment" as a standing order, where prices are computed and don't lie in rows. Whoever signs has to choose the place.

**What others act on has a topic of its own. What only its holder moves is a row, and its kind says how it may move.** A ticket that may be passed on once is a row that says "passed on: 0". Its kind's program never changes, so asking it makes nobody wait.

**Without a name.** The hidden proof stands where the signature would, and is made for this one entry, so nobody can take it along. It gives a *mark*: the same for one person and one question, and linked to nothing else. "Only once" is then a row with that mark. Only a fixed few questions can be answered hidden, each with a circuit of its own: today a right, a message and a total. A program of one's own can't, since that would take the general prover we don't build.

## Whom a topic lets in

```text
{ key, until, may: pay (which currency, how much a day, to whom) | act | change this list | open }
```

**Only my own keys write to my topic as often as they like.** Anybody else gets at most one place there at a time, for something that I or the rules have named: and each is limited in how often it can come:

| Who | How often |
|---|---|
| Whoever I set something aside for, to fill up | as `takes` says |
| A helper, to propose a change of my list | once in a waiting time, also if it was stopped |
| Anybody, to finish a change that has waited | once: only a finish that goes through takes a place |

*An asset's issuer isn't among them.* Who is frozen stands in a topic of the asset, and a payment in such an asset brings the path to it.

*The reason is a search* (Namlu session, 2026-12-23; I ran it again): whoever may write often can hold up my own payment with each entry they have left, and break no rule. It takes 2 to 5 messages undisturbed, 13 to 23 if all three of the table come at once, and against 20 entries of an agent it would take 82 to 125.

**A change of who may write comes before every other entry,** and one by two keys before one by a single key. An ordinary entry gets a vote once its date has come; a change by one key may be dated up to 5 s ahead, one by two keys up to 10 s (proposed, not measured). So nobody can date past somebody with more keys. It goes by what an entry does and not by who sent it.

**Taking off a writer who can't change the list works at once with one key.** Every other change of the list needs two at once, or waits.

- *Why:* otherwise a stolen phone, or an agent in its own topic, could hold up the very entry that is to stop it, by dating small entries ahead.
- *What it gives:* the longest time no longer depends on how many entries they have left: 5 to 9 one-way messages at most, for an agent as for a stolen phone. (The same search. It leaves out hostile proposers who let rounds run out.)
- *What it costs:* the next payment after a change of the list waits a few seconds.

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
| A device, a card | a **writer** of that topic, with what it may do |
| An agent's allowance, a permission, a subscription, a hold, an escrow | an amount **set aside**, below |
| A helper for recovery | somebody named in that topic who may propose a change of its list, one at a time |
| A contract, a pot, a treasury, a vote among people | a topic with a program |
| A currency | a topic with its supply and its laws. "Nobody can freeze it" is one of them |
| A standing offer | a topic of mine with my rule and what I set aside for it |
| Changing the rules, recovery | a program's act that waits, and can be stopped |
| Being a member, being present | writers of the log's own topic, with a time at which it runs out |
| A message, a receipt, a right from another log, a bridge, a checkpoint | a vote and a path to a row |
| A question about such a row ("at least 5", "one group in common") | a program. The time it asks about is given to it, since it knows no clock |

## Is a person's account a resource like any other?

**Yes, and that saves most.** Devices, permissions and helpers are three tables with rules of their own today (Specs 13 and 15). Devices become the row above, and permissions an amount set aside, below.

- *A lost phone* is a writer taken off. Its new owner is a hostile writer with my own key, which is why such a change comes first.
- *A silent key holds nobody up.* An entry takes a place when it is there, and nobody reserves one.
- *Two different entries under one number* can only come from my own devices. That device gets no further place until I name it again.

## Set aside

**My agent doesn't write to my topic. It spends from one of its own,** which is filled from mine as often and as much as I allow. That is the same as a hold at a hotel, an escrow, a deposit, a subscription and a standing offer:

```text
set aside = { of: me, amount, for: a topic, takes: how much and how often it may take, back: when I get it back alone }
```

- **It stays mine and is shown as mine** until it is taken. The kernel keeps the row, checks each taking against it, and needs no program to give it back.
- *For an agent:* back at any time, without the agent. *For a hold or an escrow:* back on its last day, or before that if the other side lets go. Every such row has a last day, or anybody could keep somebody's money for good.
- **`takes` and `back` are said in a few fixed words** (amounts, days, signatures) that the kernel understands. If a program decided when I get my money back, I'd be in its hands again.
- *What it costs:* a filling can hold me up once, by 6 to 8 messages, and what is set aside for an agent I can't spend elsewhere without taking it back first.

*In trial:* that things then hold nothing at all, and "everybody can leave" holds without a proof. **A proof stays needed where something is pooled:** where what I get back depends on what others did, as with shares in a pot.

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

1. A hostile writer in the model. *First answer: no,* so only my own keys write often, and a change of who may write comes first. Both come from a search over the steps of one topic. The model with several topics has to take them in, with proposers who let rounds run out.
2. Write the stock account as a program and measure an everyday payment against today's. If it is slower or larger, this falls.
3. Go through Spec 13 act by act and show where each ability went. **Nothing may be lost.**
4. Say each spec in these six words. What cannot be said so goes on the list above.
