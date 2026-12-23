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
| `can(state, who, time)` | this person can do this now | everyone who holds shares can take out their part |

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
3. **`can` survives the others.** *If somebody can take something out, then after any allowed step by others, and after any payment in, they still can, and get no less.* "No less" belongs to it: otherwise the way out could remain while others empty the pot. Where value may fall, as in a market, or a way out ends at a certain time, the sentence of the law says so.
4. **What `can` gives is accepted** by the base laws and by the laws of every resource it writes, together. A law "nothing is ever allowed" is safe and locks the money for good. So whoever adds a law proves this anew.

A way out may rely only on resources that were there before. Otherwise two could rest on each other, and neither would hold. *(Not thought through.)*

For the kernel, once: *no accepted entry changes a resource without its `step` having held*, and *an entry that leaves out a law is refused.*

**Whoever submits code never writes the statement it is judged by.** The base laws come from the ledger and the laws from the resource. Somebody who makes a resource writes laws for that one only, on top of the base laws. If they are weak, that harms those who put something in there, and the sentences show it.

## 5. When laws change

- **Every change waits,** tightening too, unless it is proved to mean the same. Loosening takes away what others relied on. Tightening can refuse their acts, and with them their way out.
- While it waits, `can` holds under the old laws, and everybody who holds something in the resource is told, or in one that relies on it. The state there is must meet the new `always`.
- **Code that relied on a changed law goes on,** since its own resource's `step` is run in any case. Its label then says that it relied on an earlier law.
- What code only *reads* elsewhere, its own laws do not guard. If it relies on something there, that belongs in its own `step`, over rows it names. What cannot be said that way is trust, and is shown as such.
- *Strict, chosen when a resource is made:* if a law it relies on changes, only the ways out stay open until those who hold something agree. Not the default.

## 6. When a law has a hole

If every tightening waits, a hole stays open while the pot is emptied. Three means, each chosen when the resource is made and visible before the first deposit:

1. **A speed limit, with nobody in charge.** A law of the resource itself: no more than a set part leaves in a day. It bounds the loss through any hole that `step` still sees, also one in the way out, where stopping would not help. Its price is that leaving takes longer, and `can` says how long.
2. **Holders can stop it.** Those who together held a set part of the shares, such as a tenth, for at least a set time stop everything but the ways out, at once and for a limited time. The same shares can do that once in a period. Nobody is named. Somebody could buy a tenth to annoy others, but cannot keep anybody's money in.
3. **Somebody named can stop it,** with the same limits. Nobody, unless the resource says so.

**None of them exists for a person's account, nor for ku itself.**

## 7. Allowances of machines

Computing time, memory, storage and bandwidth on others' devices are accounts like any other, with the law "never below zero". Submitted code runs only against such an account, and the free units of Spec 14 §3 are one. What a run used is counted by the program's own meter, the same on every device. What cannot be counted alike everywhere, such as time by the clock, can be no law.

## 8. Open

- Whether laws are written in Rattle or in Rust with Lean. Both trials do the pot with shares first: it needs the kept total, the way out and late deposits at once.
- What `step` costs beside the submitted code, to be measured. Only if it is too dear is it worth thinking about leaving it out for proved code.
- How a searcher finds acts that break `always` or take away `can`, and how much it has to try before a client says "searched".
- How shares held for some time are shown by named rows alone (section 6).
