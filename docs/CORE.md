# The base on one page

Status: proposal of 2026-12-23, for discussion. Mostly reasoned: what is proved says so. **Built since:** topics with a state tree each, money in accounts that only their own word lets go, gives and wants, accounts with a program, people's accounts as `account` programs in the kit/wallet/page, laws that a ledger checks ([03](specs/03-RESOURCES-AND-AUTHORITY.md), [04](specs/04-PROGRAMS.md), [14](specs/14-TOPICS.md), [17](specs/17-LAWS.md)). Not built: writers and readers of a topic as rows. Where a spec says otherwise, the spec holds until this is agreed.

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
3. *It carries out gives:* so much of this account goes to that one, on the word of the account and nobody else.

**What somebody has is in accounts, and nothing leaves one but by its own word:** a key's by its signature, a program's by the answer of the program that its id names. *Conditions are a program's:* money that is offered, pledged or held lies in an account under `terms`, whose first words say who may let it go, for at least how much, only to whom, from and until when ([specs/17-LAWS.md](specs/17-LAWS.md) §2). Contracts hold nothing that isn't theirs, unless they are a pool.

**All that an entry asks are asked at once, and answer with gives and with what they want.** The book puts them beside what the signers give and want: *each account has what is given from it, and everybody gets what was wanted for them, from others, on top of what was theirs already.* All of it is carried out, or none.

**Proved for whatever they answer** (Lean, about the model and the book's arithmetic; [specs/03-RESOURCES-AND-AUTHORITY.md](specs/03-RESOURCES-AND-AUTHORITY.md) §6): nothing is made or lost; nothing leaves an account but by its own word; everybody gets what was wanted for them; the order of the answers doesn't matter. So most programs need no proof and may be written in any language.

- *A program changes nothing else,* but for its own state. A currency's own program alone can make more of it, within its laws.
- *An entry touches only topics that it names.*
- *A hidden amount* would be a second form of an account, with its proof. Open.

**A proof stays needed where something is pooled or somebody is chosen:** what my share of a pot is worth, or that the highest bid wins.

**What it can't say:** "buy wherever it's cheapest at this moment", where prices are computed. Programs don't hear each other's answers.

**What that rests on:** a program really is a function of what it is asked. The conditions are in Spec 17 §3.

**What others act on has a topic of its own. What only its holder moves stays in their account,** and a unit of an asset says by its kind how it may move. A ticket that may be passed on once is a unit whose kind's program never changes, so asking it makes nobody wait.

**Without a name.** The hidden proof stands where the signature would, and is made for this one entry, so nobody can take it along. It gives a *mark*: the same for one person and one question, and linked to nothing else. "Only once" is then a row with that mark. Only a fixed few questions can be answered hidden, each with a circuit of its own: today a right, a message and a total. A program of one's own can't, since that would take the general prover we don't build.

## Whom a topic lets in

```text
{ key, until, may: pay (which currency, how much a day, to whom) | act | change this list | open }
```

**Only my own keys write to my topic as often as they like.** Anybody else gets at most one place there at a time, for something that I or the rules have named: and each is limited in how often it can come:

| Who | How often |
|---|---|
| Anybody, to take what my terms let them in each period | once in each period they name |
| Whoever holds one of my keys, a helper too, to ask for a change of my list | one waits for each of three keys |
| Anybody, to carry out a change that has waited, or one that my keys have signed | once: only one that goes through takes a place |

*An asset's issuer isn't among them.* Whether somebody is frozen in it stands in a topic of its own, which only the asset's freezer writes, and never in theirs.

*The reason is a search* (Namlu session, 2026-12-23; I ran it again): whoever may write often can hold up my own payment with each entry they have left, and break no rule. It takes 2 to 5 messages undisturbed, 17 to 23 if all three of the table come at once, and against 20 entries of an agent it would take 82 to 125.

**A change of who may write comes before every other entry,** and one by two keys before one by a single key. An ordinary entry may be dated up to now, or right after the last one in its topic; a change by one key may be dated up to 5 s ahead, one by two keys up to 10 s (proposed, not measured). So nobody can date past somebody with more keys. It goes by what an entry does and not by who sent it.

**Taking off a writer who has no word in the list works at once with one device, and so does switching off any other device's right to give something away.** Every other change of the list takes two of three keys at once (passkey, recovery code or helpers, more than half of the devices), or one and a wait. One rule for accounts and ledgers, in Chronolog ([Spec 13 §1](specs/13-people.md)).

- *Why:* otherwise a stolen phone, or an agent in its own topic, could hold up the very entry that is to stop it, by dating small entries ahead.
- *What it gives:* the longest time no longer depends on how many entries they have left: 5 to 9 one-way messages at most, for an agent as for a stolen phone. (The same search. Hostile proposers add up to three rounds that run out, with two among seven members.)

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
| An agent's allowance, a hold, an escrow, a deposit, a loan against a pledge | an account under `terms` |
| A subscription, an agent's monthly amount | terms with a `period`, or a right with one in my account |
| A helper for recovery | one of those who together count as that topic's recovery code |
| A game, a shop, a treasury, a vote among people | a topic with a program |
| A pot with shares, an insurance, a market maker | the same with laws, since it owns what lies in it |
| A currency | a topic with its supply and its laws. "Nobody can freeze it" is one of them |
| A standing offer | terms that name nobody. If the price isn't a fixed one, a program of its own |
| Changing the rules, recovery | a program's act that waits, and can be stopped |
| Being a member, being present | writers of the log's own topic, with a time at which it runs out |
| A message, a receipt, a right from another log, a bridge, a checkpoint | a vote and a path to a row |
| A question about such a row ("at least 5", "one group in common") | a program. The time it asks about is given to it, since it knows no clock |

## Is a person's account a resource like any other?

**Yes, and that saves most.** Devices, permissions and helpers are three tables with rules of their own today (Specs 13 and 15). Devices become the row above, and permissions to spend become rights in an account.

- *A lost phone* is a writer taken off. Its new owner is a hostile writer with my own key, which is why such a change comes first.
- *A silent key holds nobody up.* An entry takes a place when it is there, and nobody reserves one.
- *Two different entries under one number* can only come from my own devices. That device gets no further place until I name it again.

## My money and my agent

**My agent doesn't write to my topic. It spends from money set aside that names it,** an account under `terms`, or by a right with a `period` in an account of mine.

- **It stays mine and is shown as mine** until it is taken, and I get it back at any time without the agent. A hold or an escrow comes back on the last day I wrote into it.
- **The conditions are a few fixed words** (amounts, times, who) in a program whose laws are proved and which nobody can exchange under me. If another program decided when I get my money back, I'd be in its hands again.
- **A payment counts only if it isn't something that was theirs already,** which the book checks. Otherwise somebody could pay with money they may take back.
- *An account for a person or for anybody has topics of its own,* so strangers who use it take no place in mine.
- *What it costs:* money set aside that others draw from by the period can hold me up once each period, by 5 to 6 messages, and what is set aside I can't spend elsewhere without taking it back first.

**What speaks against it, and the answer:**

| Worry | Answer |
|---|---|
| The everyday payment must stay as small and fast as now | The stock program is part of the book's module. An account that names no program has it. So a payment has the same bytes and does the same work. That the fast way and the program agree is one theorem |
| Nobody should need a proof to set a daily limit | A limit is a setting. Only somebody who brings a program of their own needs a proof |
| Somebody brings a bad program and locks themselves out | One law for programs of persons' accounts: *the owner can always go back to the stock program*, after the usual wait |
| A bridge promises that a balance falls only with its owner's signature | It keeps that promise for accounts with the stock program, which it knows by its hash. For others it promises what it does for contracts, and the client says so |
| Hidden balances | The stock program checks the proof as today. **What a program of one's own may do with hidden amounts is open** |

## Where it is entangled today

1. Devices, permissions and helpers, as above.
2. *Settled on 2026-12-24:* an object could lie with a holder *and* have a guard program. Now there are only accounts, some with a program.
3. *Settled on 2026-12-27:* a vault needs no check of its own that knows what a person is. It goes by the money book and the contracts, and an account of several devices is a contract like any other (Spec 07 §8).
4. *Settled on 2026-12-27:* the guards against "twice" were three and a bit. An entry in the log is the guard for a signature, so there are no running numbers. Who pays for an entry that others write signs that by itself, with a number of its own (Spec 15 §2).
## Before anything is built

1. A hostile writer in the model. *First answer: no,* so only my own keys write often, and a change of who may write comes first. Both come from a search over the steps of one topic. The model with several topics has to take them in, with proposers who let rounds run out.
2. Write the stock account as a program and measure an everyday payment against today's. If it is slower or larger, this falls.
3. *Done on 2026-12-27:* where each ability of persons and devices went is in [Spec 13 §1](specs/13-people.md).
4. Say each spec in these six words. What cannot be said so goes on the list above.
