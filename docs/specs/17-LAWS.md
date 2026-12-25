# Rows, programs and laws

Status: rows (§2), programs (§3) and contracts with proofs for those that pool or choose (§4) are built: [03](03-RESOURCES-AND-AUTHORITY.md), [04](04-PROGRAMS.md). Lanes, standing orders, laws that a ledger checks before it lets somebody's code in, and all of §5 to §9 are design. What is marked *proved* here is proved in Lean about a model and about programs as functions (`experiments/laws/lean/Rows.lean`, branch `laws-trials`, `16bbf7f`). What is proved about the running rules is listed in Spec 03 §6.3, and about the contracts in Spec 04 §7. What is said about Chronolog and Rattle was read in their code and documents on 23 December 2026.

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

**In the kernel** (`crates/ledger/src/rows.rs`, and in Lean `Rows.lean` with `Accounts.lean`; the bytes are in [03-RESOURCES-AND-AUTHORITY.md](03-RESOURCES-AND-AUTHORITY.md) §2.1):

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
- **A row may be laid in lanes, 64 at most, and each lane is a row of its own,** with its share and the terms. There is nothing above them. A shelf with 100 apples or an offer of 1,000 ku for dollars has several, and a take reads and writes one of them. There are no more lanes than pieces, and if they don't divide evenly, the first lanes get one piece more. A lane that is used up goes like any row. *Things that differ, such as seats, are rows of their own.* (ac23, `LaneRows.tla`, no error found; a purchase needs no closing.)
  - **A lane's name holds the date on which it was laid,** beside the id of the entry that laid it and its number. So whoever finds no such lane knows what that means: once a complete closing covers that date, it is used up for good; until then it may still arrive, and nobody can say.
  - *After a change of who orders* ([09-LEAST-WORK.md](09-LEAST-WORK.md) §4), a laying entry that was given up never comes back. It is laid anew, with a new date and so with new names. An entry over all or nothing that didn't get into every lane it names is given up too.
  - **The buyer's device picks a lane with enough left, at random.** Whatever comes from one lane is one entry, and as quick as a whole row. So whoever lays the row makes a lane hold several usual purchases: for 1,000 dollars rather 8 lanes than 64, which are for a crowd. Half of an offer with 64 lanes writes 32 topics.
  - *From the button to final,* with 10,000 pieces in 64 lanes: 0.4 s usually and 0.5 s for 99 of 100 at six purchases a second; 0.5 and 0.7 s at a hundred. Nearly sold out, 1.2 to 1.5 s for 99 of 100. (ac23, `tla/lanes.py`, reckoned with 100 ms a message.) By date in one topic a crowd waited 18 s.
  - **An entry over several lanes of one row says which it means** (reasoned, not simulated):
    - *Up to so much, whatever these lanes still have.* Each lane counts by itself and gets votes at once, and what was paid too much comes back with the result. In its signer's topic the entry has one place.
    - *All or nothing.* It waits 1.1 s, and somebody may be quicker in one of them.
  - **Taking back is the first kind, by the owner,** and needs no rule of its own. A sale in between spoils nothing, so a busy shop can change its price at any time.
  - *Neither a number of parts nor a smallest amount is needed:* `per` is both. Whoever takes less than a piece pays for a whole one, and for whole pieces the price is exact (`price_covers`). *Not "only in multiples":* in an auction for the second price somebody lets go of up to 30, and it may sell for 20. A mere ratio would be a trap: 20 ku for at least 3 apples once bought 1 apple for 6 (`no_mere_ratio`). Whoever wants a rate writes `per` 1.
  - *For the laws, lanes are rows,* and whoever takes from several never pays less than out of one (`lanes_are_rows`).
- **A single thing that many want doesn't go to whoever pressed first.** Somebody close to the members who sees a purchase can buy it themselves: 94 times in 100 if votes come at once, and always with the wait of 0.3 s, since they can date theirs back (simulated on 2026-12-23 with ac23's `place`, a buyer and one such rival beside all six members). By date alone it would be the same. For such things there is the auction. *On a shelf it does no harm:* the buyer gets the next piece.
- *How long at worst,* with one hostile member of six and a rival in every place: 5 s for one row, 8.9 s for a purchase through a shelf (from before there were lanes). Usually a purchase takes 0.3 to 0.4 s, and one over several rows 1.3 s. (Reckoned, 100 ms a message.)
- **What a thing must not leave out, it counts itself.** A bid is an act: it lays the row, and the house writes "the highest so far" in its own topic, or refuses it. So the house never has to see all rows, and nobody has to notice that one was left out. **The end moves on with each late bid,** by 10 s unless the house says otherwise and never less than 2, and each bid is higher by at least a set step. Otherwise whoever sees the last bid can still date one at the end for about a second (`tla/auction.py`). A row that somebody lays without that act is not counted and isn't bound by it. It is the rule for money that arrives in a pool (section 4).
- **What that means for whoever builds a thing** (afcb): a program can't count or list the rows by it. It sees only those that an entry names. So whoever needs a total keeps it in their own topic. And a member who doesn't hold the rows' topics can't tell whether a list of offers they were shown is complete. Where that matters, the thing keeps the list. The kernel has no total and no list of its own.

**Leaving and being taken.** A bound row is never open to both on one day (`never_both`). For an unbound one it goes to whoever reaches the members first, and leaving has no precedence. *Precedence was a guess, and the search spoke against it:* in a shared topic each one who left held up trade by 1.8 s, a crowd of 1,000 for half an hour, and somebody with 1,000 rows could do it on purpose. With a topic for each row nobody has to be let through first. A bid is bound while the auction runs, so there nobody leaves.

**A standing order is what fills a row again.** `{ lays: a row, every, from, until, device, instead: whether it takes the last one's place }` stands in my topic. When it is due anybody may set it off, once in each period, and it lays that row from my balance, or nothing if there isn't enough. Its amount is held out of the daily limit of the device that made it as long as it stands ([13-people.md](13-people.md) §5). **An order says whether the new row takes the last one's place.** For an agent's purse it does: what is left in the last one comes back in the same entry, so the purse is filled up to its amount ("up to 20 a week") and there is never more than one. Otherwise an agent that isn't used has twelve after a year, and whoever takes it over has them all. For rent it doesn't, or a landlord who sleeps for a month would lose it. (Reasoned.) **A period that was missed is not made up for,** unless the owner wrote so. Otherwise a page nobody opened for a year pays twelve times at once. So a subscription or an agent's month needs no money set aside for later months. It is the one thing by which somebody else's entry spends from my topic, and giving one needs the right `grant` ([13-people.md](13-people.md) §2.4). *Never twice in one period* is proved of the function that says what to lay (`once_each`).

*Why it is a row and not a program in my topic:* only the owner may lay a row from their balance. A program that does it would speak with my voice, and whoever could change it would have all I own. The choice belongs one step later: the row that is laid can name a program, and that one decides within it.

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

**All pools have one form** (a7236, `Pools.lean` in the trial). A pool has so much of each asset, and so many shares are out. A step is anything at all: join, leave, trade, lend, pay back. Somebody's own rule proposes it, and **it goes through only if one share isn't worth less afterwards.** What "worth" means makes the kind: a list of what each asset counts, or the product of two for a market maker. Proved of every such pool, whatever rule was submitted:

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

### An example: a fund that others trade for

People pay into a fund. Whoever qualifies submits a trading strategy, which gets some of the money for a time, may buy approved assets alone, and in the end all of it is back in the fund's own asset. *Decided on 2026-12-23 after a7236's trial. The laws of all pools above and those of `risk` are proved about the Rust program itself (`experiments/laws/rust/pool` on `laws-trials`, `aaf224d`; run again for this page: translated anew, no hole, only Lean's three usual axioms). What this rests on besides: that Charon and Aeneas translate the Rust rightly, and the compiler. It is a trial and not part of the ledger yet.*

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

- **Every change waits,** tightening too. It waits at least as long as the longest way out takes, and on top of that `noticeMs`, the time in which people can be expected to look. A resource whose way out has no longest time cannot change its laws. Whoever has begun to leave leaves by the laws under which they began.
- *Where nobody else's money is pooled in it,* a change counts at once. That goes for every thing that only answers for rows: they keep their own conditions, whatever its program says tomorrow.
- **While it waits, every admitted program is checked against the new laws,** without its author doing anything. There are three ways for it to pass:
  1. *One proof for all:* whoever changes the laws shows that what kept the old ones keeps the new ones. Then every program goes on.
  2. *The old interface stays,* as a thin layer over the new one, proved once. Programs go on unchanged.
  3. *A new proof for one program,* from anybody. A proof needs no trust in whoever wrote it.
- **What passes in none of these stops when the change takes effect,** and the ways out stay open. Everybody who holds something there is told while the change waits, and how many programs would stop is shown to those who decide about it. By default a change that would stop programs others use needs their holders' consent. Nobody should be put off a running system because they were not looking.
- *A thing gets a second question later* with a layer that makes an answer to the new one out of any answer to the old (proved for functions, `through_a_layer`). So programs that answer the old one go on.
- *New code under the same laws* needs none of this. It is admitted and takes over.
- *The checker had a fault:* that is a change of the laws as well. Until it is in force, section 9 applies. The base laws hold in any case, so a faulty checker endangers what lies in resources that rely on it, and no person's account.

## 9. When a law has a hole

If every tightening waits, a hole stays open while the pot is emptied. Three means, each chosen when the resource is made and visible before the first deposit:

1. **A speed limit, with nobody in charge.** A law of the resource itself: no more than a set part leaves in a day. It is checked at every step and rests on no proof. So it bounds the loss through any other hole, also one in the way out, where stopping would not help. Its price is that leaving takes longer.
   - *It goes by a queue that nobody can jump.* Whoever leaves announces it and gets the place behind what is announced already. If the day's part went to whoever asks first, a thief could use it up each day and keep the others in. A part for each holder would not bound the whole: whoever makes shares through a hole would get a part for those too.
   - *The day's part goes by the most that was in the resource during the last ten days, rounded up* (for a tenth a day). By what is left it would shrink each day and never end. By all that was ever paid in, somebody could raise it by paying in and out. Unrounded, a small pot would never pay.
   - *So with a tenth a day everybody is through at most ten days after announcing it,* whatever others do, since nobody can announce more than is in there (20,000 random runs of 80 days with large sums going in and out: never more than ten). That is what the way out promises. It holds as long as the laws have no hole. If they have one, those who announced before the thief still get theirs. *It does not stop a thief who has money:* whoever pays in 9,000 raises the day's part to match, and can take 1,000 through the hole on the first day.
2. **Holders can stop it.** Those who together held a set part of the shares, such as a tenth, for at least a set time stop everything but the ways out, at once and for a limited time. The same shares can do that once in a period. Nobody is named. Somebody could buy a tenth to annoy others, but cannot keep anybody's money in.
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
- How shares held for some time are shown by named rows alone (section 9).
- **Hidden amounts in rows.** The kernel's line is a sum with known factors, so a hidden proof could show it, with one more range for each owner. Whoever takes a part has to know what is in the row, or take all of it. Reasoned only.
- **Standing orders and lanes in the kernel.** Rows are there (§2, "In the kernel"), each with its terms beside what is left. Laying one in several lanes, with the date in their names, isn't.
