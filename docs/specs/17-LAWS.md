# Resources with laws

Status: design, by reasoning. Nothing here is built, modelled or proved. Two trials build against this page, one in Rattle and one in Rust with Lean. What their examples show wrong is corrected here.

It belongs beside [03-RESOURCES-AND-AUTHORITY.md](03-RESOURCES-AND-AUTHORITY.md) and changes what a guard is there. Spec 16 (being written) says who may change code and laws.

## 1. What it is for

People and their agents submit code that acts on things others use too: a pot, a market, an account, an allowance of computing time. Nobody can read all that code. **So the thing itself says what must hold, and any code may act on it that keeps to that.**

**A resource is a topic with laws.** It is a contract's account, a currency or an allowance. The laws belong to the resource and not to the code. So code can be replaced freely as long as the laws stay.

| Law | What it says | Example, for a pot with shares |
|---|---|---|
| `always(state)` | this is so in every state | the pot holds at least what the shares are worth |
| `step(before, act, after)` | an act may change this and nothing else | whoever takes out gives up as many shares |
| `can(state, who, time)` | this person can do this now, or can begin now and is through by a named time | everyone who holds shares can take out their part, within ten days |

Each law is one sentence for people and one ordinary function. The sentence is shown before anybody puts something in.

**It takes the place of three things there are today** (Spec 03): the predicate that guards an object, the one asked when an object is made (`checkOnInit`), and the one that judges mints and burns of a currency (`policyPredicateRef`).

## 2. What runs, and what is only stated

**Only `step` runs in the ledger.** It is asked at every change, also of code that is proved.

- *`always` would have to go through all rows*, and no rule may do that ([14-TOPICS.md](14-TOPICS.md) §3). A sum over all shares needs a kept total, and `step` checks that a share and the total change alike. `always` then follows from the first state and `step`. It runs only when a resource is made, on its first state, and in tests and searches.
- *`can` runs on a person's device.* It gives back **the act itself and what it yields**, and the device or a test tries it. A function that only answers "yes" would prove nothing.
- *A proof is a label:* "never refused, and there is always a way out, relying on law X of Y". It names the hashes of the laws. Safety never rests on it alone, and what a step costs does not depend on it.

## 3. What the kernel does

1. The entry names its topics, with read, write or add. For each resource that is **written**, the kernel reads its row as it was before. That row holds the hash of its laws.
2. The laws' code is in `program/<hash>`. If that topic is not named, the entry is refused with `topic:not_named`, before any submitted code runs. **The author never chooses the laws.** A device that lacks the code asks for it, and that is no refusal.
3. The submitted code runs, within its limit of work, and gives back changes. It writes nothing itself. A change to a topic that was not named as written refuses the entry.
4. **The base laws,** which are in the kernel and nobody can leave out: nothing is made or lost, and nothing leaves an account without whoever holds it or the laws of the resource that holds it.
5. For each written resource its `step`, by the laws from **before** the entry. All must hold. A new resource is asked for `always`.
6. All of it counts, or none.

**`step` sees** the named rows of its own resource before and after, what comes in and goes out, who signed, the entry's own time, and rows of other resources that the entry names as read. It has three answers: *holds*, *broken*, and *not seen* if it asks for a row that is not named. The last is `topic:not_named` and never "broken".

- **An addition is not asked.** Whoever pays into a resource reads nothing there, conflicts with no other payment in, and cannot be refused by a stranger's law. A cap is still possible: deposits lie in a place of their own until an act takes them in.
- *The fee and the device's running number* are never asked about. They change also when an entry is refused.
- *Nothing runs when a window closes.* "On Friday it goes to the highest bidder" is an act that anybody may enter, and `can` has to give it.
- *Changing a law is an act of its own.* No entry can loosen a law and use that at once.
- *Between two ledgers* there is no common state. A law there can rest only on facts already proved.

## 4. What has to be proved

For each set of laws, by its author, in either language:

1. **`always` follows from `step`.** *If the first state meets `always`, and every step from a state that meets it is allowed only if the next one does too, then every state meets it, whatever is paid in between.*
2. **More money never breaks a law.** *Whatever is allowed in a state is allowed with the same outcome in that state with more paid in.* Otherwise a deposit that arrives late could turn an accepted entry into a refused one, and nothing would be final by account (Spec 14 §6). "At most 100 in the pot" fails here.
3. **`can` survives the others.** *If somebody can take something out, then after any allowed step by others, and after any payment in, they still can, get no less, and get it no later than the law names.* "No less" belongs to it: otherwise the way out could remain while others empty the pot. Where value may fall, as in a market, or a way out ends at a certain time, the sentence of the law says so.
4. **What `can` gives is accepted** by the base laws and by the laws of every resource it writes, together. A law "nothing is ever allowed" is safe and locks the money for good. So whoever adds a law proves this anew.

A way out may rely only on resources that were there before. Otherwise two could rest on each other, and neither would hold. *(Not thought through.)*

For the kernel, once: *no accepted entry changes a resource without its `step` having held*, and *an entry that leaves out a law is refused.*

**Whoever submits code never writes the statement it is judged by.** The base laws come from the ledger and the laws from the resource. Somebody who makes a resource writes laws for that one only, on top of the base laws. If they are weak, that harms those who put something in there, and the sentences show it.

## 5. When laws change

- **Every change waits,** tightening too, unless it is proved to mean the same. Loosening takes away what others relied on. Tightening can refuse their acts, and with them their way out.
- **It waits at least as long as the longest way out takes,** and on top of that `noticeMs`, the time in which people can be expected to look. A resource whose way out has no longest time cannot change its laws. Whoever has begun to leave leaves by the laws under which they began.
- *Where nobody else holds anything in it,* as with an offer of one's own (section 7), a change counts at once.
- While it waits, `can` holds under the old laws, and everybody who holds something in the resource is told, or in one that relies on it. The state there is must meet the new `always`.
- **Code that relied on a changed law goes on,** since its own resource's `step` is run in any case. Its label then says that it relied on an earlier law.
- What code only *reads* elsewhere, its own laws do not guard. If it relies on something there, that belongs in its own `step`, over rows it names. What cannot be said that way is trust, and is shown as such.
- *Strict, chosen when a resource is made:* if a law it relies on changes, only the ways out stay open until those who hold something agree. Not the default.

## 6. When a law has a hole

If every tightening waits, a hole stays open while the pot is emptied. Three means, each chosen when the resource is made and visible before the first deposit:

1. **A speed limit, with nobody in charge.** A law of the resource itself: no more than a set part leaves in a day. It bounds the loss through any hole that `step` still sees, also one in the way out, where stopping would not help. Its price is that leaving takes longer.
   - *It goes by a queue that nobody can jump.* Whoever leaves announces it and gets the place behind what is announced already. If the day's part went to whoever asks first, a thief could use it up each day and keep the others in. A part for each holder would not bound the whole: whoever makes shares through a hole would get a part for those too.
   - *The day's part is measured by what was in the resource when the queue began, and all that was paid in since.* By what is left it would shrink each day and never end. Without what was paid in, somebody could pay in much, announce it at once, and hold up all behind them.
   - *So with a tenth a day everybody is through at most ten days after announcing it,* whatever others do, since nobody can announce more than is in there. That is what `can` promises. It holds as long as the laws have no hole. If they have one, those who announced before the thief still get theirs.
2. **Holders can stop it.** Those who together held a set part of the shares, such as a tenth, for at least a set time stop everything but the ways out, at once and for a limited time. The same shares can do that once in a period. Nobody is named. Somebody could buy a tenth to annoy others, but cannot keep anybody's money in.
3. **Somebody named can stop it,** with the same limits. Nobody, unless the resource says so.

**None of them exists for a person's account, nor for ku itself.**

## 7. Consent of somebody who is not there

"I am willing to act on offers of this kind, and others may trigger it for me." Up to here the code acts for whoever enters it. This is the other direction, **and it needs nothing new: a standing offer is a resource of my own, with my rule as its law.** Call it a stall. I put into it what I am willing to give, and anybody may enter an act that my law allows.

*Example:* my stall holds 100 apples. Its law: "apples leave only if at least 2 ku for each come into my account, no more than 50 a day, until Friday. I can take everything back at any time."

**A trade** is one entry over the stalls of both sides, and of a market if there is one. The `step` of each is asked by itself, and it counts only if all hold. Three or more can trade in a ring the same way. What I get goes into my account as an addition, which makes nobody wait.

| | |
|---|---|
| Who names my rule | Nobody has to. It is the stall's law, so the kernel finds it (section 3) |
| What it may read | what `step` sees: the stall, what comes in and goes out, who enters it, the time, and rows elsewhere that the entry names, such as a price. All as they were before the entry, so nobody can move a price and use it in the same one |
| Who pays for its work | whoever enters it, also if it is refused. If I want to share in that, my law lets some of the stall's money go there |
| If it cannot say yes or no | then it is no. Only *holds* is consent. A row not seen, a limit of work reached or a fault refuses the entry, and nothing of mine changes |
| What I can lose | what lies in the stall, whatever fault my rule has |

- **Why not straight from my account:** then strangers could take places in its order, and my own payments would have to wait for them. And a fault in my rule would put all I have at risk. Whoever wants it all the same gives the stall a permission for their account, with a limit ([15-ONE-WAY-FOR-EACH-THING.md](15-ONE-WAY-FOR-EACH-THING.md) §3).
- *The price is that the money is set aside.* One stall can carry several offers over the same money, since a law may say "this or that".
- **Whoever enters it takes the worst for me that my law allows.** If I take 2 and somebody else gives 3, the one between goes to whoever puts the entry together, unless a law says otherwise. So the kit asks for the least I accept, and a market's law can say who gets the difference.
- *Taking it back* goes by the order like everything else: a trade that got its place before counts.
- *It is public.* Everybody can read what I would accept.
- *Consent without money,* such as taking on a task or voting by a rule, is the same: the stall holds a permission to act for me in that one matter.
- A stall that many want is a queue like every contract. Several stalls run side by side.

**What the ledger can promise a marketplace** by this: the market's laws hold for everybody, each side's own laws hold for them, and the code that finds who fits with whom need not be trusted by anybody. The worst it can do is find nothing, or keep a difference that nobody claimed.

## 8. Allowances of machines

Computing time, memory, storage and bandwidth on others' devices are accounts like any other, with the law "never below zero". Submitted code runs only against such an account, and the free units of Spec 14 §3 are one. What a run used is counted by the program's own meter, the same on every device. What cannot be counted alike everywhere, such as time by the clock, can be no law.

## 9. Open

- Whether laws are written in Rattle or in Rust with Lean. Both trials do the pot with shares first: it needs the kept total, the way out and late deposits at once.
- What `step` costs beside the submitted code, to be measured. Only if it is too dear is it worth thinking about leaving it out for proved code.
- How a searcher finds acts that break `always` or take away `can`, and how much it has to try before a client says "searched".
- How shares held for some time are shown by named rows alone (section 6).
