# Rows, programs and laws

Status: rows (§2), programs (§3) and contracts with proofs for those that pool or choose (§4) are built: [03](03-RESOURCES-AND-AUTHORITY.md), [04](04-PROGRAMS.md). So is letting somebody's code in under a law, and stopping it again (§5, §6; `crates/ledger/src/admission.rs`, `packages/kit/src/laws.ts`). So are lanes and limits for each period (§2; `lanes` and `standing` of a laid row, `takeAcross` and `standingPurse` in `packages/kit/src/rows.ts`). So are the three means against a hole that nobody has found yet, and the wait before a pool gets another program (§8, §9; `crates/contracts/leaving`, the market's `limit`). So is going over to other laws (§8; `nextLaws` of an ask). The builds of §5 and §7 on the log itself are design. Where a trial is named (`experiments/`, a7236), it lies on the branch `laws-trials`. What is marked *proved* here is proved in Lean about a model and about programs as functions (`experiments/laws/lean/Rows.lean`, branch `laws-trials`, `16bbf7f`). What is proved about the running rules is listed in Spec 03 §6.3, and about the contracts in Spec 04 §7. What is said about Chronolog and Rattle was read in their code and documents on 23 December 2026.

It belongs beside [03-RESOURCES-AND-AUTHORITY.md](03-RESOURCES-AND-AUTHORITY.md). Spec 16 (being written) says who may change code and laws. How builds run on the log is Chronolog's (`docs/DERIVATIONS.md`).

## 1. What it is for

People and their agents submit programs that work with what belongs to others: a shelf, an auction, a lending pot. Nobody can read all those programs. Two things make that safe, and the first does most of the work:

1. **What somebody puts in stays theirs, and says itself how it may leave.** The kernel looks after that. So a bad program can't take anything, whatever it answers, and it needs no proof.
2. **Where that isn't enough, the thing has laws,** and only a program that is proved to keep them gets in. That is so where money is *pooled*, and where somebody is *chosen*.

| Example | What is needed |
|---|---|
| Shelf, exchange, standing offer, loan against a pledge, subscription, an agent's purse | rows |
| Rental with a deposit, ride with escrow | rows, and a program that anybody may write |
| Auction | rows, and one law: the highest bid wins |
| Pot with shares, lending to whoever comes, insurance, automatic market maker | laws and proofs |
| Fund that others trade for (section 4) | two pools, one within the other |

## 2. Rows

```text
{ owner, what, n, lanes,                       see below; one if it doesn't say
  by:    a thing, a person, or anybody          who may let it go, besides the owner
  least, of, per                                for each begun `per` of it the owner gets at least `least` of `of`.
                                                Without `per` the whole row is one piece
  only:  one it may go to
  from, until                                   days. `until` is a day, or so many days from when it is laid
  bound: whether the owner waits for `until` too
  form:  in which form the owner takes what they are paid: free, unless this says otherwise }
```

**A balance is a row with nothing attached.** Whoever wants to offer, pledge or set something aside lays a row with conditions.

**An entry names who signs and which things are asked.** All see the same rows, and answer with **takes**: so much of this row goes to that one. The kernel checks each take against its row, and one line for everybody:

> All that is due to me for all my rows in this entry, and what I said I want in all, has to come to me from others in this entry, in the form that I wrote down. Where I wrote none, that is free of conditions.

All takes are carried out, or none.

**Proved, whatever things answer and whoever signs:**

| | |
|---|---|
| Nothing is made or lost | `nothing_is_made` |
| For all that leaves me I get at least what my rows say, each of them its own price | `nobody_loses`, `each_row_is_paid` |
| I can always leave, alone, and no thing is asked: at once, or from the day I wrote down myself. Nobody can move that day or my conditions | `always_leave`, `my_day_stays` |
| A row that names none of those who spoke stays as it was | `untouched` |
| In whatever order the answers are put together, everybody ends up with the same | `no_order` |
| Only the owner attaches conditions | `only_owner_binds` |

**Rules that only trying showed:**

- *The price is rounded once for each row* in an entry, not for each take. Otherwise 15 and 1 of 16 cost more than 16.
- *Only whoever is named may hand a row back,* besides the owner. Otherwise any stranger could take down everybody's offers.
- *Only the owner lays a row with conditions,* for themselves or for somebody else. What anybody else takes arrives free. Otherwise a thing could tie up my money on its way back to me, or give a deposit "only to the landlord" so that it can take it on from there (`no_way_round`).
- *A payment counts only in the form that whoever is paid wrote down,* and that is free unless they say otherwise. Otherwise I could pay with money that I may take back for nothing (`false_money`). And if only free things counted, a pledge would be no payment: who lends either couldn't ask for the watch at all, or would get it on the borrower's terms, "back for 1" in place of 110 (`no_other_terms`). A form is the whole condition, compared field by field. Nothing counts for two forms.
- *"At least 5 for each 0" is refused.* It would be a price of nothing.
- *Who signs writes down how much they want in all,* and puts in what they will pay. A rate alone let 6 ku go for one apple when three were wanted, and what is left open goes to the thing.

**In the kernel** (`crates/book/src/rows.rs`, and in Lean `Rows.lean` with `Accounts.lean`; the bytes are in [03-RESOURCES-AND-AUTHORITY.md](03-RESOURCES-AND-AUTHORITY.md) §2.1):

- An entry names its rows, each once: a balance, or a row that was laid. Each take names one of them, how much, to whom, who says so, and what is attached. *A take from a balance that attaches nothing is a payment.*
- A row's id is a hash over the transition and the take's place in it. All of the row lies in one record in its topic: terms, form, owner, asset, amount. One with nothing left is deleted.
- What a take brings lands free in the receiver's balance, or in a new row. Neither can be used in the same entry, since every take is from what was there before.
- Laying a row, and paying into a balance, is an *add* in [14-TOPICS.md](14-TOPICS.md) §3. Taking from either is a *write*.
- *A form that has a form itself* can't be asked for, and whoever pays with one has paid nothing.
- The two kernels agree on every refusal, on the uses below and on random deals (`conformance/row-scenarios.ts`).

**What is filled in when a row is laid,** and nowhere else:

- *"Whoever lays this"* becomes their name, for `by` and `only`. It is written as a name that no place can have.
- *"90 days"* becomes the day, counted from the day of the entry, on which all devices agree. `until` is one field with two forms, so nobody can write both.
- *Forms are compared as they were written, before anything is filled in.* So a lender's words have to be used exactly: "until day 95" on day 5 is refused, though it is the same day.

So a lender can be asleep. Their offer says "100 for whoever brings a watch that only they may have back for 110, within 90 days", and it holds for whoever comes, on whatever day (`pledger_only`, `asleep`).

All of this is in the model, with everything above proved in it.

**What it is used for, each checked in the model:**

| | As rows | Program |
|---|---|---|
| Shelf | apples, at least 5 ku each | only for extras, such as a fee |
| Standing offer, matcher | two rows that name nobody. Whoever fits them together keeps what is over | none |
| Loan against a pledge | the watch is the lender's. The borrower alone may have it for 110, until day 90. Both sign the entry in which 100 goes one way and the watch the other. As a standing offer too, while the lender is asleep | none |
| Agent's purse | an amount for the agent, back at any time | none |
| Rental | the deposit, only to the landlord, bound until day 60 | one that says how much. The worst it can do is what the deposit allows |
| Ride | the fare is the driver's already, and may only go back to the rider, until day 3. So silence pays the driver | one that hears the rider |
| Auction | the painting from 10 up; bids bound until the day after. The losers' rows aren't touched, and count as their own again from that day | the house, with one law (section 4) |

**Where a row lies: each in a topic of its own, `row/<id>`,** whoever it is by. In its owner's topic strangers could take places before the owner's own payments ([10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md) §3), and in one shared topic everybody would wait for everybody. Laying a row is an addition there and makes nobody wait. *Searched* (ac23, `tla/market.py`, dates, votes and delays as bad as can be, 100 ms a message): 1.8 s at most, for leaving as for taking, whatever others do. In one shared topic it is 1.3 s and half a second more for each entry of others.

- **Only an entry whose take goes through gets a place there.** Members judge that as in Spec 10 §3, item 5: the topics of those who sign, and that of the thing, come first. So when it is the row's turn, what the taker pays and what the thing answers is settled, and only the row is left to look at.
- *Several rows in one entry* are voted on together, after the signers and the contracts. If one of them is gone by then, the entry has no effect in any, but has had a place in the others. **After one such place at a row, whoever wants that row alone goes first, until the next closing.** Otherwise each such entry costs the owner a second, without end; so it is one second in all. Not only until one of them has had effect, since a lane goes on after a purchase. (Searched by ac23. To bar only the entry that lost isn't enough, since the next comes from another account. Voted on one after the other, an entry over 100 parts with a further row missing would stop a shelf for some 10 s.)
- **A member waits up to 0.3 s, once for each place, for an earlier dated entry** which it has named in its signer's topic and which is still being decided there. Otherwise somebody who watches one buyer and always buys first in the same lane keeps them out for 10 s, for 11 parts; with it, 0.6 s (`tla/lanes2.py`). It is almost the rule for closings ([10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md) §3), so one function does for both. *For what a member can't judge at all, nobody waits.*
- *An entry counts against its sender's limit as many times as it names topics.* Otherwise three entries cause a hundred agreements.
- *A row that is gone never comes back,* so nobody names an entry over it. In a proposal it still counts, since others may not have seen that yet. After an entry over several rows, nobody can judge the next one in them until that one is in or out.
- **A row may be laid in lanes, 2 to 64 (built), and each lane is a row of its own,** with its share and the terms. There is nothing above them. A shelf with 100 apples or an offer of 1,000 ku for dollars has several, and a take reads and writes one of them. There are no more lanes than pieces, and if they don't divide evenly, the first lanes get one piece more. A lane that is used up goes like any row. *Things that differ, such as seats, are rows of their own.* (ac23, `LaneRows.tla`, no error found; a purchase needs no closing.)
  - **A lane's name follows from what was signed:** the transaction that laid it, the place in it, and the lane's number (`laneIds`). It holds no date, since whoever signs doesn't know when the entry will count. Whoever finds no such lane asks for the mark of what that transaction carries out once ([14-TOPICS.md](14-TOPICS.md) §3): if it is there, the lane is used up for good; otherwise it may still come, until the transaction's own time is over.
  - *All lanes of one entry together* count against the 512 topics that an entry may name, so eight offers of 64 lanes do not fit in one.
  - *After a change of who orders* ([09-LEAST-WORK.md](09-LEAST-WORK.md) §4), a laying entry that was given up never comes back. It is laid anew, with a new date and so with new names. An entry over all or nothing that didn't get into every lane it names is given up too.
  - **The buyer's device picks a lane with enough left, at random** (`takeAcross`; how it is split over several is proved, `fromLane`). Whatever comes from one lane is one entry, and as quick as a whole row. So whoever lays the row makes a lane hold several usual purchases: for 1,000 dollars rather 8 lanes than 64, which are for a crowd. Half of an offer with 64 lanes writes 32 topics.
  - *From the button to final,* with 10,000 pieces in 64 lanes: 0.4 s usually and 0.5 s for 99 of 100 at six purchases a second; 0.5 and 0.7 s at a hundred. Nearly sold out, 1.2 to 1.5 s for 99 of 100. (ac23, `tla/lanes.py`, reckoned with 100 ms a message.) By date in one topic a crowd waited 18 s.
  - **An entry over several lanes is all or nothing,** like every transaction. It waits 1.1 s, and somebody may be quicker in one of them. *Whoever would rather have whatever is left* sends one entry for each lane, and each goes through or fails by itself. So "up to so much" needs no rule in the kernel, nothing is paid too much, and nothing has to come back.
  - **Taking back is one entry for each lane, by the owner,** and needs no rule of its own. A sale in between spoils nothing, so a busy shop can change its price at any time.
  - *Neither a number of parts nor a smallest amount is needed:* `per` is both. Whoever takes less than a piece pays for a whole one, and for whole pieces the price is exact (`price_covers`). *Not "only in multiples":* in an auction for the second price somebody lets go of up to 30, and it may sell for 20. A mere ratio would be a trap: 20 ku for at least 3 apples once bought 1 apple for 6 (`no_mere_ratio`). Whoever wants a rate writes `per` 1.
  - *For the laws, lanes are rows,* and whoever takes from several never pays less than out of one (`lanes_are_rows`).
- **A single thing that many want doesn't go to whoever pressed first.** Somebody close to the members who sees a purchase can buy it themselves: 94 times in 100 if votes come at once, and always with the wait of 0.3 s, since they can date theirs back (simulated on 2026-12-23 with ac23's `place`, a buyer and one such rival beside all six members). By date alone it would be the same. For such things there is the auction. *On a shelf it does no harm:* the buyer gets the next piece.
- *How long at worst,* with one hostile member of six and a rival in every place: 5 s for one row, 8.9 s for a purchase through a shelf (from before there were lanes). Usually a purchase takes 0.3 to 0.4 s, and one over several rows 1.3 s. (Reckoned, 100 ms a message.)
- **What a thing must not leave out, it counts itself.** A bid is an act: it lays the row, and the house writes "the highest so far" in its own topic, or refuses it. So the house never has to see all rows, and nobody has to notice that one was left out. **The end moves on with each late bid,** by 10 s unless the house says otherwise and never less than 2, and each bid is higher by at least a set step. Otherwise whoever sees the last bid can still date one at the end for about a second (`tla/auction.py`). A row that somebody lays without that act is not counted and isn't bound by it. It is the rule for money that arrives in a pool (section 4).
- **What that means for whoever builds a thing** (afcb): a program can't count or list the rows by it. It sees only those that an entry names. So whoever needs a total keeps it in their own topic. And a member who doesn't hold the rows' topics can't tell whether a list of offers they were shown is complete. Where that matters, the thing keeps the list. The kernel has no total and no list of its own.

**Leaving and being taken.** A bound row is never open to both on one day (`never_both`). For an unbound one it goes to whoever reaches the members first, and leaving has no precedence. *Precedence was a guess, and the search spoke against it:* in a shared topic each one who left held up trade by 1.8 s, a crowd of 1,000 for half an hour, and somebody with 1,000 rows could do it on purpose. With a topic for each row nobody has to be let through first. A bid is bound while the auction runs, so there nobody leaves.

**What comes again and again has two forms, both built, and neither fills a row anew.** *Set aside:* a row with `standing` lets others draw up to so much once in each period, out of what lies there (`standingPurse`); a period in which nobody draws is gone, and the owner can have back what is left at any time. *Not set aside:* a right with a `period` in an account of the account program takes from what the account has then, or nothing if there isn't enough (`grant`; [04-PROGRAMS.md](04-PROGRAMS.md)). Whoever is to be paid calls for it. A third thing in the kernel that lays a row again when it is due would do nothing that these two don't.

**A balance is shown in two parts:** what is free, and what others may still take or what I have bound.

**A device's daily limit counts what it lays,** in the same way as what it pays. Otherwise a stolen phone would lay a row for the thief.

**A freeze stops a frozen owner's rows that aren't bound.** A bound one goes on, since its owner has given it out of their hands already: a borrower gets their watch back though the lender is frozen. What comes back from it to the frozen owner is frozen again, and whoever takes it can be frozen like anybody. So binding can delay a freeze and never get round it. Whoever issues the asset sees for each owner the latest day until which something is bound.

**What rows can't say:**

- *Only if 100 come together.* Somebody can take mine alone (`taken_alone`).
- *What I get goes back on the shelf at another price.* So no automatic market maker.
- *A debt without a pledge.*
- *Buy wherever it's cheapest at this moment,* where prices are computed. Things don't hear each other's answers. Whoever signs chooses the place, or the offer is open to anybody.

**The border: what is only set aside needs no proof, what is pooled does.** *Having* a share is a row. What the share is worth is a law of the pool, and the kernel alone lets a pool give everything away (`a_pool_can_rob`).

## 3. Programs

**A program is a function from what it is shown to an answer.** It writes nothing and calls nothing. A thing is a program with a topic: it is shown the rows that name it and its own, and answers with takes, with what it must get, and with what changes in rows of its own that hold no value, such as the state of a game.

**It may be written in any language** that gives a WebAssembly module, on these conditions (reasoned, not tested):

- no imports: no clock, no names, no other things. A day is part of the question;
- a new instance for each question, so nothing is left from an earlier one;
- what it is shown comes in a fixed order;
- work, depth of calls and memory are counted, with the same limits on every device;
- no instruction whose result may differ between devices: no threads and no relaxed vector instructions. Floating point is allowed. WebAssembly fixes each result to the bit, except which "not a number" comes out, and Chronolog rewrites every module so that this is always the same one. Functions such as `exp` are part of the module, so they too are the same everywhere;
- every amount in its answer is a whole number. A strategy or a price model may reckon with floats as it likes; what it hands over is judged by the ledger, whose own rules use none, since a sum that rounds could make or lose something;
- whoever asks it copes with any answer, and with none.

**What a bad program can still do:** choose unfairly, refuse, let a bound row lie until its day, and keep what a signer left open. The tool shows people that before they agree, with what each can still lose.

**Whoever enters it pays for the work,** also if it is refused. If a program fails or reaches its limit, that is a no, and nothing changes.

*A market where everybody brings their own logic* is a thing that asks other people's programs. It asks so that no answer can break its promises: a stall says from what price it sells, and not yes or no to each offer. Then "more money is never worse" holds for every rule anybody submits, and *a rule that isn't shown who asks can't favour anybody*. Both are proved, also about the Rust of the trial. So these rules need no proof either, and nobody has to look at them again.

## 4. Laws, where something is pooled or somebody is chosen

**The laws speak about the program and not only about what it just did.** That says more than a check after each step could:

| A law about | Example |
|---|---|
| every run | no share is ever paid twice, whatever is entered |
| two runs compared | it does not matter who made a bid: if two people exchange their bids, they exchange what they get |
| what it costs | never more than 50,000 units, and it always ends |

The second cannot be seen in any single run (proved): a rule that gives the first seat a better price does in every single run exactly what one of two honest rules would do. **How much a program costs neither language can say yet.** Until one can, its own meter bounds that.

**First ask whether the law can go.** Often the thing can ask its question so that no answer breaks it, as in section 3. *The same answer for inputs that are alike* means that the answer depends only on what they have in common. So only that is shown, wherever the owner can compute it. An auction rule that is shown the amounts and not the seats can't favour a seat.

**All pools have one form** (`crates/contracts/pool/proof/Pools.lean`; the last two points in `Mandates.lean` of [the mandate](../../crates/examples/mandate/README.md)). A pool has so much of each asset, and so many shares are out. A step is anything at all: join, leave, trade, lend, pay back. Somebody's own rule proposes it, and **it goes through only if one share isn't worth less afterwards.** What "worth" means makes the kind: a list of what each asset counts, or the product of two for a market maker. Proved of every such pool, whatever rule was submitted:

- whoever keeps their share never has less in it, whatever others do (`my_share_keeps`);
- taking out one's part of everything always goes through, in every state (`can_leave`), and the rule isn't even asked;
- a pledge that goes home by its row leaves no share worth less, *if it counts no more than what it is bought back for* (`goes_home`). Counted lower, it would be a gap: the pool doesn't hear of the row, and a friend could join before it does;
- only spending may make shares worth less, and only after a notice in which everybody can still leave with no less than before (`time_to_leave`).

**What is left is proved once, by whoever makes the thing.** Each law has one sentence for people, shown before anybody puts something in. A pool proves at least:

1. **It keeps its promise.** If its state is sound, then after any entry it is sound again.
2. **More money never makes anybody worse off.**
3. **There is a way out, and it survives the others.** *If somebody can take something out, then after any entry of others they still can, get no less, and get it no later than the law names.* It is given as an act that can be tried, with what it yields. Where value may fall, the sentence says so. Nobody's way out may rest on a step that somebody else has to take.

*A way out that adds up rows* also has to be shown never to end without an answer. Adding amounts of one asset cannot, since there is never more of it than was issued. Otherwise the pool keeps a total.

An auction house proves that the highest bid wins. **If it doesn't, people are shown: "This house may choose as it likes."**

**A law that says "never" can be had by a check in the program.** Where it says "always answers" or "alike for all", the check's "no" can itself break it. There the law names an answer to fall back on. The same goes for a submitted rule that runs out of work, which may happen just when a certain person is about to win: the thing then decides by a rule of its own whose cost is known.

**If a program reads another thing's row,** it is proved for every value that the other's law allows. A lender goes by an exchange's price. The exchange says "it moves by at most a tenth a day", and the lender says "covered for two days at any price that allows". Lending 80 percent of the pledge keeps that, 85 does not. Whether the price is true, no law shows.

**Money that arrives in a pool is not counted until it is taken in.** Anybody can pay into it at any time, also late, and no such payment has a place in the pool's own history. So its program does not see it. It sees what it has *counted*, and an act "take in 50" moves that much over, or is refused if less has arrived. Anybody may enter that act.

- *So what a step does never depends on when a payment arrives,* only on whether enough has. The price of a share is final as soon as the pool's own history is.
- *Without it that would be false.* 100 lie in a pot with 100 shares, and somebody joins with 100 for 100 shares. If 100 more had arrived just before, those 100 shares would take from the others (found and proved in the trial).
- *Whoever joins shares in what has arrived and is not yet counted.* So a device takes in what it sees before it lets somebody join.

**The base laws stay in the kernel** and rest on no proof by an author: those of section 2.

### What a condition may rest on

| | What it can use of the log's real state | What it can't |
|---|---|---|
| **A check when the entry counts** | Everything the entry names, as it stands at that very place: balances, positions, who holds which badge, how much was traded today. Of topics that it doesn't write, a signed state of a set age | Rows that the entry doesn't name |
| **A proof about the program,** made once | No single state, but *all* of them: "in every sound state, whatever anybody enters, it stays sound" | The numbers of today |
| **A hidden proof about a state** | That something holds in a signed state, without showing whose row it is. Today only fixed questions, such as "has this right" | Conditions that somebody writes for themselves |

**The first two belong together.** A check looks at the real number, such as "less than a tenth is in this asset", and the proof shows that with this check the promise holds in every state. So the check stays small, and nobody proves anything anew when the state changes.

**What neither can:** the price in the world outside, which is somebody's word; that a buyer will be there tomorrow; and what somebody intends.

### Two examples

- **A fund that somebody else trades for** ([examples/fund](../../examples/fund/README.md)). It has one owner. The strategy is let in because it is proved to keep the fund's law about every trade, and the owner can always take the money out. It runs, and a test has the real checker look at the proofs.
- **A fund that many pay into** ([crates/examples/mandate](../../crates/examples/mandate/README.md)). Each strategy gets a pool of its own with a limit to its loss, so it needs no proof. The rules and their laws are there in Rust and Lean. No contract uses them yet.

## 5. How a program with laws gets in

*Only things that hold a pool or choose between people go through this (section 4).* Everything else is entered as it is.

**The build is an ordinary derivation on the log:** a pinned program over pinned inputs, which gives the same bytes on every device.

```text
source ──▶ compiler ──▶ module ─┐
laws of each resource used ─────┼──▶ checker ──▶ "this module keeps these laws"
proof ──────────────────────────┘
```

**Safety rests on the checker, not on the compiler.** The statement that is checked names the hash of the *module*. A faulty or hostile compiler then only makes something that does not pass. So the compiler may run anywhere, also on the author's own machine, and the proof may come from anybody, such as an agent.

- *In Rattle* the published theorem of the WebAssembly backend is of this kind (`module_meets_claim`). It starts from the compiler's intermediate form, so laws about the code itself speak of that form and not of the text. How such a module becomes a contract: [RATTLE.md](../RATTLE.md).
- *In Rust with Lean* the proof speaks of a translation of the source. There the translator and the compiler have to be trusted, and both belong among the pinned programs. **That is a difference that counts when choosing.**

**What a resource's row holds** is two hashes:

| | |
|---|---|
| `laws` | the way out (section 6), what the owner puts around every program, the exact statement to be proved with a gap for the program's bytes, and the checker with its limits, in whose memory the law and its library lie (`LawsSpec` in `packages/kit/src/laws.ts`) |
| `code` | the module with the resource's own operations. It gets in by the same door |

So a resource names its checker by its laws, and another checker is a change of the laws. Whoever wants to check gets the law as one file and makes the checker of it and of the general one, bit for bit ([RATTLE.md](../RATTLE.md)). There is no list of approved checkers. A client can have a label for those it knows.

**Being admitted is a row that is written once,** `admitted/<hash of laws and module>`. All resources with the same laws share it. An entry that asks such a program names that topic as read, which makes nobody wait, since it never changes. If it is not there, the entry is refused (`program:not_admitted`). That one look is all it costs at each step.

**Whoever submits a program never writes what it is judged by.** The statement comes from the laws, and the build itself writes the line that joins the resource's code with the submitted one. Rattle's own documents say that it does not defend against hostile source, build files or libraries. So:

- the checker is given the finished proof in the form its kernel reads, and no source text, macros, scripts or search;
- no proof with a gap, no axiom beyond those the laws name, no foreign code;
- **the law is read on its own, before anything of the submitter's is there,** so that no name or notation of theirs can change what it says;
- **whatever is taken as checked already, such as a library or an interface, is the output of a pinned derivation** and never something the submitter brings along.

**An author gets one of three answers:** it fits; it breaks this law, with an example in plain numbers; or it is *not seen*, with what is still to be shown. Only the first lets a program in. In the trial a search over 2,379 small cases found an example for both programs that were wrong.

**A law shows only what it says.** One share, somebody gives 1,000, the next one joins with 500 and gets no share by rounding. Nobody else lost anything, so every law held. So whoever puts something in names the least they want for it, and the kit asks for that.

**The aim is that the text is what runs.** The proof reaches from the module back to the compiler's intermediate form. For the last piece, from there to the text, the front end that is written in the proof language itself would have to be the definition of the language on the log. That is a large piece of work, and it gives "laws about the source code" its full meaning.

**Until then the source kept beside the module is only the author's word,** unless the build itself ran on the log (section 7), or until somebody compiles it again and gets the same module. No safety rests on that, but people and agents read the source. So a client says which of the two it is.

## 6. How others know

A check of a whole strategy takes 5 to 8 seconds and some 550 MB on a laptop, a large one 42 seconds and 730 MB, and its checker is a module of 106 MB (measured, [RATTLE.md](../RATTLE.md)). Not every device can repeat that, and none in the middle of working out the ledger. **So members who can run it say so, and the entry that admits the module carries what they said.**

- Whoever wants a program admitted enters source, module and proof, and pays for the check from an allowance.
- Members who have run it sign a claim, the kind Chronolog has for every derivation. Nobody has to be drawn for it.
- **The claims of *L* + 1 enrolled members admit it.** At most *L* lie, so one of them is honest and has run it. That is the assumption the whole ledger rests on already ([10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md)). With *L* = 10 that is 11 claims, about 36 KB, once for each program.
- The outcome follows from the entry's bytes, alike on every device. It holds for good, also when those members leave later.
- *Somebody who only copies others* is the danger here. So each first enters a hash that covers their own name and the marks of their run, and shows it when enough have done so. The marks stand for all that the run used and left in memory. Everybody who ran it has the same, so the entry that admits is refused if two differ (`admit:other_marks`).
- **Everybody may repeat it,** and a careful person's device does so before it relies on a program. A claim that turns out false convicts whoever signed it. The program is stopped: nobody can ask it any more (`program:convicted`), its owner included. What was final stays.
- **What a conviction needs** is a signed refutation by *L* + 1 enrolled checkers. At most *L* lie, so one of them is honest and has seen the check fail. One checker, or *L* who agree among themselves, stops nothing.

**After that the way out answers.** The laws name one contract as the `exit`. Its hash is part of the laws' own hash, beside the hash of all the rest, so an entry's bytes show which one a thing agreed to when it began (`Instead` in the ask, `wayOut` in the kit).

- *The kernel lets it answer for a thing in one case alone:* the thing's own program is convicted under the thing's laws, and these laws name this very contract. Whoever asks chooses nothing, so nobody brings in a stand-in of their own, not even one that was let in under the same laws.
- It is the owner's contract like any other, and does what they wrote. That of the [example](../../examples/fund/README.md) (`fund_exit`) shares its source with the fund's own part and does all of it but trade: the owner takes money out, or puts in another strategy that was let in.
- It needs no checkers, also when none can be found any more. It isn't checked against the laws either, so **who puts money under a law reads its way out** as they read the law.
- The thing keeps its program, and with it the conviction, until the way out says what it becomes.
- Laws without a way out are possible (`exit: null`). Then what lies in a thing whose program is convicted stays there.

*A small proof of the run,* which any phone could check, is not worth it now. The Lean check of Chronolog's core takes 2.0 billion units, and by the times measured for its prover that would be one to three weeks on one computer (calculated).

## 7. Building in Chronolog's Unix

**The log has a Unix, so a build is a script that runs there,** as on any computer: a shell, files, processes that start others, `make`-like steps, and Clang. Compiling C in it is a claimed build already: the key covers the command, the image and every file it read, and two people get the same bytes (`docs/DESKTOP_APPS.md` in Chronolog OS). Checking a proof is one more command in that script. So nothing here needs a build system of its own.

**Everything runs as WebAssembly:** the checker, the compiler, the search for proofs, and what they make. What is missing for that gets built in Chronolog, for every program and not only for this (list below). The emulated Linux machine, itself WebAssembly, is there to compare with and for tools nobody has ported. No build that the ledger relies on needs it.

**Rattle's own build is made for this.** Its reference build is a Bash script in which every step is one run of the checker that prints a file for later ones: 721 runs for a ten-line program. So it falls into pieces that can be claimed one by one, run side by side and never be repeated. What stands in the way is one kind of step that takes 4.05 GB, because it loads the whole standard library each time. *Not tried in Chronolog yet, neither way.*

**What a repeatable build shows, and what it does not.** It shows that this text gave this module with these tools. That closes the gap between text and module as far as one trusts the tools. That the module keeps the laws, only the checked proof shows.

### What has to be built

| Primitive | Today | What it gives |
|---|---|---|
| **Deep recursion.** *Built,* on a branch for the release after 0.3.7 (`docs/WASM_DEEP_CALLS.md` in Chronolog) | At most 1,024 nested calls, large functions counting for more. Browsers have a limit of their own, so a higher number does not help | A program's stack lies in its own memory, by a step in the build that turns deep calls into data. Then a proof may nest as deeply as memory allows, alike on every device |
| **Load once, continue many times.** *Built,* on the same branch: a program writes itself out with what it loaded (`docs/WASM_IMAGES.md`) | Memory is kept in pages by their hash, and a resident process can be forked from a checkpoint without copying | The standard library is loaded once and kept as such a checkpoint, and each step of a build goes on from there. Rattle's largest steps take 4.05 GB because each loads all of it |
| **More memory** | At most 4 GB for a process, 64-bit memory is refused | First, load only what is used. 64-bit memory after that, once it is measured what still needs it and every browser we support has it |
| **Steps that are kept** | `cc` is a claimed build by command, image and files read. A run that reaches its limit leaves nothing behind | The same for every command. So a build goes on where it stopped, runs side by side on several devices, and repeats nothing that somebody has done |
| **Rattle's tools as commands** | The checker's two cores (1.2 and 1.3 MB) pass Chronolog's limits for engines and compiling, and still need a fixed upper limit of memory. A small finished proof took 141 MB and 40 to 70 ms (measured in the trial, outside Chronolog). For Lean a checker runs on the log already | `antt` and the compiler with its WebAssembly backend in the image, beside `cc` |
| **Admitting by claims** | A claim only spares a device the work, and lapses when its signer loses the right to decide | A rule by which *L* + 1 claims *admit*, counted at the entry's place, for good. The check runs before the entry, which brings the claims |
| **Keeping what counts** | Content nobody names may be dropped | Laws, module, source and proof are kept as long as the module is admitted |

**In this order:** deep recursion and loading once are there. Next comes the checker as a command, with claims, and then the compiler on the log. Until that is done, compiling Rattle and finding proofs happen outside, which section 5 allows.

How large proofs of such programs get, and what checking them costs, is not measured.

## 8. When laws change

**Laws never change; a thing goes over to others.** A law is named by its hash, so another word in it is another law, and whatever was let in under the first stays let in there. *So nobody's program stops because somebody else wants another law.* What can change is which laws one thing is under. That takes three things, in one entry:

1. **The thing's own word.** Its program answers with `laws`. That answer is written by the owner's part around the program that was handed in, which the laws name (`shell`), so whoever wrote a strategy has no say in it. Once the program is convicted, the way out has that word: if the checker had a fault, the thing gets away from it like this.
2. **The entry names them** (`nextLaws` in the ask). Whoever signs it has them before their eyes, and its bytes show which admissions are read.
3. **Its program was let in under them,** the one it has or another that comes with the entry. Otherwise the entry is refused, and the thing stays as it was.

Laws can be exchanged for others but not dropped, and a thing that had none can take some. That it is so is proved for whatever a program answers (`goes_over_to_what_was_let_in`, `laws_stay`), and Rust and Lean decide the same on every way of it (`conformance`, *going over to other laws*). The [fund](../../examples/fund/README.md) shows it with real strategies.

**How a program comes to be let in under new laws** is the same as under the first: `L + 1` checkers run its proof (§6). For whoever makes that proof there are three ways, and *the log need not know which it was,* since each ends in a whole proof about one program's bytes:

- *One proof for all.* Whoever wants the new laws proves that what keeps the old ones keeps the new ones. With that lemma, the proof that each program has already becomes one for the new laws, without its author.
- *The old interface as a layer.* The new laws name an owner's part that puts the old question to the program and makes the new answer of the old one (proved for functions, `through_a_layer`). Programs go on as they are written.
- *A new proof for one program,* from anybody, such as an agent. A proof needs no trust in whoever wrote it.

An own kind of entry for the first way would save the checkers the runs for each program, a few seconds each. It isn't built, and §13 says how it becomes the same door as any other.

**How long it waits is for the owner's part to say,** as with another program:

- *Where nobody else's money is pooled,* it counts at once. That goes for the fund, whose money is its owner's, and whoever trades with it names the least they want. It goes for every thing that only answers for rows too: they keep their own conditions.
- *Where people have pooled money,* it waits as long as leaving takes at the most, and `noticeMs` on top. **Built for a pool's own program** (`limit.changer` of the market, `proposeProgram` and `carryProgram` in `packages/kit/src/market.ts`). Whoever opens a pool names who may give it another program, or nobody, and then it keeps its own for good. A change also waits until everybody who has left has what is theirs, which anybody can bring about by collecting it for them. So nobody's way out is decided by a program they did not know. Whoever does nothing stays in, and nothing of theirs lapses. A pool without a limit can't be given another program, since its way out has no longest time. *The market is under no laws,* since its program is its owner's own and proved as Rust. A pool for which strangers' programs trade would hold its next laws in the same place as its next program.

**The checker had a fault:** then `L + 1` checkers convict what it let in wrongly, and section 9 bounds the loss until then. The base laws hold in any case, so a faulty checker endangers what lies in things that rely on it, and no person's account.

## 9. When a law has a hole

If every tightening waits, a hole stays open while the pot is emptied. Three means, each chosen when the resource is made and visible before the first deposit. **All three are built** as a base in plain Rust, `crates/contracts/leaving`, whose laws are proved over that very source. The market has them as its `limit`. A person's app shows what they have coming and by when, and offers to collect it (`formal/pay/Pool.lean`).

1. **A speed limit, with nobody in charge.** A law of the resource itself: no more than a set part of each asset leaves in a day by the way out. It rests on no other proof. So it bounds the loss through a hole in what a share is worth or in who has one, where stopping would not help. Its price is that leaving takes longer.
   - *It goes by a queue that nobody can jump.* Whoever leaves gives their shares back at once. What they are worth then is theirs, whatever happens to the pool later, and has its place behind what was announced before. A place is one number, how much had been announced by then, so the state holds two numbers for each asset and no list. If the day's part went to whoever asks first, a thief could use it up each day and keep the others in. A part for each holder would not bound the whole: whoever makes shares through a hole would get a part for those too.
   - *The day's part goes by the most that was in there today and on the `days` days before, rounded up,* and is settled as the day begins. By what is left it would shrink each day and never end. By all that was ever paid in, somebody could raise it by paying in and out. Unrounded, a small pot would never pay. Without today among them, somebody could be a day late.
   - *So with a tenth a day everybody is through ten days after announcing it at the latest,* whatever others do (`everybody_is_through`). And however somebody came by their shares, no more than the parts of the days that went by gets out (`only_so_much_a_day`). What people wait for is never traded away (`what_is_waited_for_is_there`), and nothing that anybody asks brings the queue to a halt (`it_always_answers`).
   - *That is what the way out promises as long as the laws have no hole.* If they have one, those who announced before the thief still get theirs. *It does not stop a thief who has money:* whoever pays in 9,000 raises the next day's part to match.
   - *Trades are not in the queue.* A trade takes one asset and brings the other, and the pool's own law is checked at each (`trade_says`). What a hole there would cost is not bounded by the limit but by stopping.
2. **Holders can stop it.** Those who together have a set part of the shares, such as a tenth, stop everything but the ways out, at once and for a limited time (`who_may_stop_it`). They show how long they have had them by laying them down in the resource, from where they can take them back at any moment. Shares count from `holdMs` after they were laid down, and again that long after each use. So the same shares can do it once in that time, also if somebody takes them out in between or passes them on. Nobody is named. Somebody could buy a tenth to annoy others, but cannot keep anybody's money in.
3. **Somebody named can stop it,** with the same limits. Nobody, unless the resource says so.

**None of them exists for a person's account, for a row, nor for ku itself.**

## 10. What it takes the place of

| Before | Now |
|---|---|
| The predicate that guarded an object, the one asked when it was made, and the one that judged mints and burns | the thing's program, and for a currency the program of the thing that issues it. *The author of an entry never chooses them* |
| Permissions to spend from an account (`SpendCap`), holds, escrows, deposits | rows, and standing orders for what comes again and again |
| A stall with a proved rule for each standing offer (this page, before) | a row that names nobody. A program only if the price isn't a fixed one |
| Consent without money, such as taking on a task for me | a permission to act, as in Spec 13. It is no row, since nothing of value leaves |
| Lists of acts, with each topic asked in the signer's order (`docs/CORE.md`, before) | takes, all asked at once |

**What is lost:** a thing can't react to another one's answer within one entry. Today's kernel can't either. Whoever trades over three places computes the amounts beforehand, names what they want at the end, and tries again if a price has moved.

Nothing runs when a window closes: "on Friday it goes to the highest bidder" is an act that anybody may enter. Between two ledgers there is no common state, so a law there can rest only on facts already proved.

## 11. Allowances of machines

Computing time, memory, storage and bandwidth on others' devices are accounts like any other, with the law "never below zero". Submitted code runs only against such an account, checks of proofs too, and the free units of Spec 14 §3 are one. What a run used is counted by the program's own meter, the same on every device. What cannot be counted alike everywhere, such as time by the clock, can be no law.

## 12. Open

- **Rattle or Rust with Lean,** for pools and for who is chosen. Both can be used today for the proofs, and a thing names its own checker. *Equal bids need a lot,* a number the kernel draws once all bids are in; how it is drawn is open.
- How hard proofs are for people's agents to find.
- **Who reads whose rows, and who rests on whose way out, must not form a circle.** A pool relies only on ones made before it, *also when its laws change*. Without the second half, 1,200 of 2,000 random histories ended in a circle of ways out (from the trial). For reading, one example shows the need, and it is not proved in general.
- **Hidden amounts in rows.** The kernel's line is a sum with known factors, so a hidden proof could show it, with one more range for each owner. Whoever takes a part has to know what is in the row, or take all of it. Reasoned only.

## 13. Laws go down the tree

> How it gets built, in four parts: [28 §4](28-WHAT-IS-LEFT-TO-BUILD.md).

*Decided by the owner on 2026-12-27. Not built. The setting, what it adds up to and the letting in are Chronolog's to build, for the programs of apps and contracts alike; the ledger's own (`crates/ledger/src/admission.rs`) goes then.*

**What a topic is made of** (decided by the owner on 2026-12-27, Chronolog's to build) has three parts:

- *program:* what it computes, with the commands it takes and sends. Laws are shown of this alone;
- *powers:* who may do what here, within which limits, under which laws and until when. Sending a command, reading, beginning a topic below, exchanging the program and changing these rows are all powers, and so is what a role may do and who holds it. A kind of topics is one form of "who": the description of a topic with blanks in it;
- *history:* who orders its entries, and what makes them final.

So a law always stands at a power, and one law holds for all powers: nobody passes on more than they have. What is *used* has to count for whoever passed it on as well, all the way up, as with the rights of an account (`crates/contracts/account`): else somebody with 100 a day passes on 100 a day to each of two, and all three together take 300. And an entry names the row of the power it goes by, so that nothing is searched and the size of a step still follows from its bytes ([07 §7.2](07-DISPUTES.md)).

Today laws lie flat. A thing names one bundle of them or none, a ledger can't say "whatever is in here keeps at least this", and the proof is about the whole bundle, so nothing can be added to it.

**A law belongs to a power, and whoever has the power keeps the law.** A topic says for each power that it gives to what is below it which laws that takes: "whoever sends `trade` to the fund keeps this one". There are two kinds of power, to send the topic a certain command and to begin something at a place, so a law for everything below is the one for beginning there. Further down laws can be added, and none is taken away, as limits already go down in Chronolog. What a law may look like stays as in §4, and it never changes (§8).

- *Nobody gains by calling themselves something else.* If a law held for "traders", a program could say it is none, and all others would need a proof that they are none. Here a program that hasn't the law hasn't the power, and one that doesn't use the power needs nothing.
- *Conditions on where* something stands are the tree's: one law for `fund/strategies/*`, another for `fund/custodians/*`. *Conditions on what happens,* such as an amount, a time or who signed, are in the law itself, which speaks of every question and its answer.
- *It takes one thing of Chronolog's:* a program names the commands it sends upwards when it is bound, beside the arrows that may form no circle. One that wasn't named is refused. So which laws a program needs is known at binding, and no step asks for it.

**What may be in there at all: a topic declares the kinds of topics it takes below itself.** This is the law on beginning something, and the one that contracts which others extend stand on. A kind is a place, such as `strategies/*`, and says:

| | |
|---|---|
| who begins one, and how many there are | a role, a person, whoever pays; or the topic's own program is asked each time, as a message to its gate |
| what its code has to keep | the laws, each proved or tested as below |
| what it gets | the commands it may send upwards, with what each takes, and its limits |
| which kinds it may have below itself | those named here, and no others |

- *How open a topic is, is its own to say,* since that depends on what it is for. Where it says nothing, what the topic above says for that place holds, as with every other setting, and the root of a log has to say it. A ledger says it at its own root.
- *Whoever takes something in answers for it.* A part below a strategy sends to the strategy and never to the fund. The strategy's law speaks of whatever it answers, whatever its parts told it, so the fund needs no law about the parts, which may be of quite another form.
- *What reaches every depth* are limits, what may be done at all, and the kinds: nobody passes on more than they have. A topic can say laws for deeper kinds too, where it wants to know what is in there: "a strategy takes in only parts that keep this one".
- *No other code gets in,* and none by exchange either: the next program of a topic is held to the kind's laws just as the first (section 8).
- *The topic above can be held to it.* That a fund takes in nothing without a certain law is itself a law about the fund, seen in its kinds alone. So whoever puts money in relies on it for strategies that nobody has written yet.

**There are three ways to keep a law.** *(The second and the third decided by the owner on 2026-12-27.)* A law of the common kind is a small program that takes one question and its answer and says yes or no.

| | What it says | What is trusted besides the checker |
|---|---|---|
| **proved over its bytes** (Rattle, [RATTLE.md](../RATTLE.md)) | yes to whatever this module answers | the model of WebAssembly |
| **proved over its TypeScript** (LemmaScript's output for Lean) | yes to whatever this text answers, as it was translated | the translator, and that the JavaScript engine does what the translation says |
| **tested each time** | the topic above runs the law on each answer, and takes a no, a stop or the end of its fuel as a refusal | nothing |

It is the same law each time, word for word, so whoever rests on it need not know which way it is kept. Whoever puts money in is shown it.

- *For TypeScript the statement comes from the law, never from the comments in the submitted file.* The translator is a pinned derivation, as in section 5. It has to give the finished terms that the small kernels read: LemmaScript now writes Lean's text, and turning that into terms takes all of Lean, which no member can run on the log. `Uint8Array` is there for Dafny alone so far.
- *So a program in any language can have the power,* also one that nobody has proved anything about. The test is part of the write: whoever sends it pays the fuel, and a no refuses the entry like any other no of a contract. A proof saves that.
- *What can't be tested* are laws about more than one run or about what a program must do, such as that two answers are alike or that it always answers. Those have to be proved, and the law says that it is of this kind.
- *A test guards the others, and not the thing itself.* A program that breaks the law gets no further with that step, and may get stuck. Who puts money into it is shown that it is tested and not proved.

**Each law is proved and let in by itself.** What a program was let in under is one row, with the laws that were shown of it and those it was convicted of. So a proof counts wherever the same law holds, one law more takes one proof more, and an entry still looks in one place, however many laws there are. At most 16 on a path.

- *The row goes by all that decides what the program does,* which in Chronolog is more than the module: its export, imports, interpreter and config too (`bindingProgramHash`). With another config it is another program, unless the law was shown for every config and says so.

- *One proof for all:* that whatever keeps law A keeps law B can be proved and let in as well, once. Then each program with A has B, and nobody's has to be proved again. The row says that B came by A and by which proof: if the program is convicted of A, or that proof falls, B falls with it, unless it was shown by itself as well. §8 left this out as a second door into a thing that pools money. It is the same door here: a statement, a proof, and `L + 1` checkers.

**A program may rest on the laws below it.** A fund's own part is proved for *every* strategy that keeps the laws of its place, also one that nobody has written yet. So proofs follow the tree: each is about one program, and says what it needs from what is below.

- *What it needs is written down where it is let in.* It is bound only where the power it speaks of has asked for that **since it was given**, or where the day has passed from which the law holds for all (below). Asking for it now is not enough: a law that came later leaves out whatever was there before, and a proof that counts on every child would be wrong. Then nothing has to be looked at when a child sends something.
- *As long as a program above rests on a law, the power keeps it.* Taking it away is refused, since children that begin later would break the proof above. First the program above goes over to one that doesn't need it.
- *It may count on this much and no more:* a child keeps its laws, or answers by its way out. A way out isn't checked against the laws (section 6). So for that case a proof has only the base laws, which hold for everybody.
- *Resting goes one way, down.* What is below may rely on the base laws of the kernel (section 2), never on a law of the program above that relies on it in turn. Otherwise each could be right only because the other is. Down a tree there is no circle, so nothing has to be checked for that. What goes sideways, whose rows one reads and on whose way out one relies, still has to be (section 12).

**A law about a branch belongs to the program at its top.** "No more than 1,000 a day leaves all of these together" is nothing that one of them can keep. The topic above keeps it with its gate ([04 §10](04-PROGRAMS.md)), and the law is about that program.

**More laws from above stop nobody.** They hold for whatever begins later, and for the next program of what is there. A thing that runs goes on under those it began with, and everybody sees which ones it hasn't. Whoever sets a law can have it hold for all from a day on: then what isn't proved by then is tested at each step, and if the law can't be tested, it answers only by its way out. That is said where the law is set, waits as every change of the rules does ([12 §4](12-CHANGING-THE-PROGRAM.md)), and never is the default.

**Fewer laws from above take nothing from anybody.** What a thing began under is no setting: it is written at the thing, beside which program it has, and compared with the program's row when that is exchanged. So nobody goes through all that is below when a law is set. People put money in because of those laws, and a program above may rest on them. So a law that goes at the top goes only for what begins later.

**A way out is the thing's own.** It fits its state, so no law from above can name one. A thing names it as it begins, as now (section 6), and it answers when the program is convicted of any law on its path.

**A person's own laws come last on the path.** Somebody who holds the app of a page to laws of their own ([19 §6](19-PROVABLE-UI.md)) adds them for their device alone. They are the same laws, shown in the same way, so what the log has let in already counts, and only what is missing is checked there.

**What nobody can prove or test, a law shuts out of the power, and of nothing else.** Only a law on beginning at the top of a log would shut it out of the log. Whoever sets one is told so before.

What has to be proved before it is built: that a program keeps every law it began under and every one that holds for all, whatever was set or taken away in which order; and that what a proof rests on holds of every child, or the child answers by its way out. What has to be measured: one law and sixteen, at letting in and at each step, proved and tested.
