# A ledger run by its own members

Status: design for review, 23 December 2026. The main path is sections 3 to 7: members who are present decide, in the order of the authors' times. An agreed order (sections 8 and 9) stays as an option.

| Part | State |
| :-- | :-- |
| Signed chains, and windows that close by themselves (Chronolog's anchors, `market` in `packages/runtime/src/profiles.ts`) | Built |
| Voters govern the log, and no owner alone (`packages/runtime/src/voters.ts`) | Built |
| Windows that close in rounds | Built as functions with random tests in Chronolog (`window-rounds.ts`, branch `member-votes`). Nobody signs by it yet |
| Presence that runs out | Built as a function (`member-presence.ts`, same branch), not wired. Checked in small groups (`formal/tla/Presence.tla`) |
| Shards | Design. Sizes calculated, the draw is open |
| Final by account | Design ([14-TOPICS.md](14-TOPICS.md) §6) |
| The fast way, by topic | Design. Checked for one place in small groups, alone (`formal/tla/OnePlace.tla`) and beside the cut (`FastAndCut.tla`) |
| Option: agreement on batches (`consensus`, Malachite in Chronolog) | Built |
| Option: what the next batch must contain, entries ordered while sealed | Design. The counting is proven (`formal/lean/ChronologLedger/Inclusion.lean`), the rule is checked in small committees (`formal/tla/ForcedInclusion.tla`) |

> **Will change with [Spec 13](13-people.md)** (persons and their devices, a transaction's new form, its price, freezing by asset): its §16 lists what in this page. That is written in here when the Rust rules, which are made for it, replace the TypeScript ones.

## 1. What it is for

The people a ledger belongs to run it. Nobody outside is trusted, and nobody inside alone. Membership is controlled, so there is no need for stakes or mining to keep out invented voters. That gives three things an open network does not have:

- **A person can have one vote**, because the log says who is a person here.
- **Room can be shared out by person**, so a flood by one takes nothing from another.
- **Members who cheat are known** and can be put out.

**In short.** Every entry carries its author's time, and that time decides the order. Nobody votes on the order. The members who are present sign, all the time, which entries they have seen and when. From that follows for each entry, within a known time, whether it is **in** or **out**. Whoever wants to take part says so, and that runs out unless it is renewed.

**Words.** *Enrolled* are the members who want to validate. *Present* are those of them who count in a period. *L* is the most who may lie, a share of all who are enrolled. *Honest* means: follows the rules on this page.

| | What still holds |
| :-- | :-- |
| At most *L* lie, messages arrive in time | Everything: one result, every entry decided in a known time, and nobody can keep an entry out that one honest validator had in time |
| At most *L* lie, messages arrive late or the network is split | One result. What is not decided stays open until messages arrive again, and what would have been in can be out |
| Too few are present | One result. Nothing new becomes final |
| More than *L* lie together | Two replicas may settle different things. When they meet, both can prove who signed twice |

## 2. Who votes, and who decides that

**Built: the voters govern.** Until now the owner of a log could name another committee alone, and so replace the ledger's members or the program itself. In a ledger under `consensus` or `market` the act that binds the ledger also hands the log to its voters. From then on more than two thirds of them must agree to

- another committee, other rules, more or fewer voters (`govern`);
- another program (`bind`);
- who enters the log and who is put out (`admit`), and who may write (`write`);
- banning a member, or withdrawing a payment that is not final (`moderate`);
- freezing any of this for good (`seal`).

Whoever held the right to put out, silence or ban a member alone could stop that member's payments.

One voter proposes, the others endorse, and the one who completes the number puts it into force (`LedgerSession.propose`, `endorse`). `changeVoters` gives the acts for a new set of voters, so that voters, number and committee change together. Several devices of one account count once. The voters are named as device keys, so a host that attests a device of its own for somebody's account adds no voter.

`voters.test.ts` tries each of these as the owner. What is left to the owner alone, and why it stops no payment:

| Left | Why |
| :-- | :-- |
| `read`: roles that only read, or also deliver keys | Who writes keeps `read` through the role that writes. It cannot be gated, since every member needs it for its own name and keys |
| `courier`: starting a key epoch | Only private domains have keys, and the ledger's is not one. A private ledger must first answer how one courier is kept from starting a key and giving it to nobody |
| `anchor`: signing finality | Counts only where a domain names owners as its signers. The ledger and the authority name the members |
| `decide`: vouching for an execution | Lets a replica skip a computation. Replicas of the ledger run every payment themselves |
| Withdrawing an invitation the voters gave | Chronolog judges it without the quorum (Spec 00 §5.1, ask 12). It keeps newcomers out until the voters give another one, and touches no member |
| Its own account and key | It pays like anybody else, and the voters cannot remove the creator's key |

- *A newcomer* joins by an invitation the voters agreed to, and pays (tested). Nobody has to agree again.
- *A flood* is not met by banning, which now takes the voters. A host limits what it takes in per key, and members share out the room by person (section 8).
- *A withdrawal* must not stop a payment at all, whoever signs it (spec 09, section 3). Until Chronolog refuses it (ask 12), the voters together could withdraw one that is not final.

Limits of what is built:

- The number needed can be 64 at most (Chronolog), so a ledger can have 95 voters.
- To admit a newcomer takes the voters too. An invitation they agree to once can admit many. That suits a ledger of people who know each other. **A ledger open to the public** takes spec 09's rule instead, once that is built: a valid payment by the holder of an account enters without its sender belonging to the log. The voters then decide only about voters, rules and programs.
- If too many voters have lost their keys, nobody can change anything, for good. **So a ledger that holds anything real needs the recovery of section 11 first.** An owner who wants to keep that power passes `voters: []`, and then the members must trust the owner.
- The votes that *order* still go by listed keys and weights, and nothing yet makes these the same people as the voters.

**Design: one vote an account.** A person listed with three devices has three votes today.

- **A voter is an account**, with weight 1. Other weights stay possible and are shown.
- **One seat key an account**, named by the person. It can belong to a phone, a computer at home or a rented server. It signs votes only: it spends nothing and changes no roles. It must keep its journal, so it is never on two machines, and a lost journal takes a new key.
- **A change of seats** follows one rule, shared with spec 09 (`formal/tla/SeatChange.tla`, there): it is an entry only with signatures of a quorum of the present committee, of a quorum of the next one, and of every new seat, each saying "we hold the state at height *h*". It acts from the next height.
- **A person who replaces their own seat key** needs one of the devices the account had before, and a wait in which its other devices can object. A sign-in attested by a host is never enough. With every key gone, the voters decide, as for a new member.

What this cannot see: two accounts of one person, or five voters who all rent from one company. Whoever admits voters has to look at that. The page shows who runs each seat, as each voter states it.

### Votes are ordinary entries

**Validating is a program like any other, and what a validator says is an ordinary entry.** It has no format, channel, store or signature of its own. The deciding half is a program already: a domain names it by its hash, and the kernel asks it. Only what it reads is special today (`AnchorStatement` in Chronolog's `log-anchors.ts`), and that goes.

- **Votes lie in a domain of their own** beside each domain they decide about, the authority's included. It has no windows, no finality and no part in any state root, so no vote decides about votes. Whether a vote counts depends only on its signature and its validator's chain. The order in which votes of different validators arrive does not matter.
- **Such a domain is chained:** every entry names the one before it from the same key. That is a setting any domain can have. Elsewhere gaps and forks are normal.
- **A vote says** what the validator has seen and up to when, by its own clock. The clock is a field of the vote, because an entry's date can run ahead of it. **A vote is never written again,** as Chronolog does with entries that came too late: that would be a second vote in the same place.
- **A validator writes each vote to its disk before it sends it.** If it loses the disk, it takes a new key.
- **A vote can also say "domain D had root R at time T".** Enough of these are what others need: another log, a vault, a new device. Then checkpoint claims and points need no signed record of their own.
- **Who may vote does not lie there.** Enrolling, being present and putting somebody out are entries of the authority, and count for a period only once they are final. If they counted on arrival, two devices could count different validators.
- **Whose vote counts goes by the time voted about,** and not by the time of the vote. Whoever has left still owes, and may give, their votes about the time when they were there. Without that nothing after a change could ever be settled.
- **No vote covers entries from both sides of a change of the rules** (Spec 12). The cut stops at the change and names the root under the old program, and the next stretch starts from it. So there is a signed state directly before the change, also in a ledger where nothing happens.
- **`closed` in a vote** says: everything dated up to *T* that I will ever list, I have listed. Whoever counts needs no clock and no round, only that and the listings. What the same validator lists later in its chain and dated up to *T* never lets anything in.
- **`also` in a vote** says: I list the same as these votes. So with many validators a listing travels once. As long as one of the named votes is missing, this vote and all later ones of that validator count only as word on which others list something, neither for "in" nor for "out". An honest validator names only votes that it holds and passes on with its own.
- **More votes never take back a decision.** Every deciding program is tested for that.
- **The beginning:** the log's id is the hash of its genesis, and that names the program and the first voters. They settle the authority up to the first change, those named there go on, and so forth.

**What it costs.** A vote covers everything since the one before, so the number of payments hardly matters, and the interval between votes does.

| 100 validators, one vote each every | Signatures to each of them, a day |
|---|---|
| 5 seconds | 5.7 GB |
| 30 seconds | 950 MB |
| 1 minute | 480 MB |

(Calculated from 3.3 KB a signature. Today's statements cost more.) So:

- **Votes are signed, and thrown away after the next checkpoint.** What stays is the result, each validator's last link, and who listed what is not decided yet. Without the last, somebody who starts from the checkpoint would count too few at the edge of a window.
- **The interval is a setting, and it is also how long a payment waits.** Shorter is faster and costs traffic.
- While nothing happens nobody votes. A hash of a chain that was signed once says "still here".
- Only validators get all votes. Everybody else gets the result with enough signatures. In a large group the drawn part votes (section 6).
- A vote names the last links of the others by one hash. The list is asked for only by somebody who has another one.

*Turned down: unsigned votes over direct links.* They would save most of the traffic, but whoever is shown two different stories could prove it to nobody.

### What signed histories rule out

**In the main path** (sections 3 and 4) a vote only says "I saw this in time". Two payments of the same money can both be in, and then the ledger's order refuses the later one. No validator has to judge it.

**In the fast way** (section 7) a vote is about a place in a topic's history, and two entries for one place exclude each other:

1. **Within one history a second one is impossible.** The program refuses it, on every device alike. It never counts.
2. **Two different histories contradict each other visibly:** two votes with the same one before them. From there on that validator counts toward no number of votes. This holds in both ways.
3. **They meet quickly,** since each vote names the last ones of the others.
4. **For large sums there is a confirmation.** The payee waits one more step and then for the same number of validators to say "I have seen these votes, and nothing that contradicts them". Then a double spend needs more than *L* liars *and* honest validators who cannot reach each other for that time. Without it, more than *L* liars are enough. (By reasoning. No model covers it yet.)

What cannot be excluded is that somebody signs two histories and shows each to somebody else. No signature prevents that. The number of votes does, up to *L* liars, and above that there is proof against each of them.

## 3. Windows that close by themselves

**What a validator signs.** One chain of statements for each period. A statement names the one before it, the validator's own time, and the entries seen since. A validator that shows two chains has lied, and both are the proof.

**Three duties**

1. The times in a chain never go back.
2. An entry dated *t* is listed only while its window is open: until *t* + `slackMs`, and after that only by the rule of section 4.
3. A statement comes at least every `intervalMs` while something is undecided. In a quiet ledger nobody signs anything.

**A question in a quiet ledger.** Then the time up to which it is closed stands still too, and a device whose payment did not get through never learns that it is out. So it may ask, naming the entry of its own that it waits for. The question counts as something undecided, and those present answer when an answer helps: once for the whole domain in each span, and not for each device. The rule is written once, in Chronolog's `docs/ORDER_RECOVERY.md` ("What a device does"), also for ledgers with one orderer.

**How an entry is decided**, with *n* present (Chronolog's `decideDomain`):

- **In**, when *(n + L) ÷ 2 + 1* validators have listed it in time.
- **Out**, when so many have passed its window without listing it that the first can no longer happen, plus *L* for those who could show somebody else another chain.
- Any two such groups share an honest validator, and an honest validator votes once. So nobody ever sees the entry in and somebody else out.

**Closing is no act.** The window for a time is closed when enough chains have passed it. Nobody calls for it, nobody signs it, and it cannot be held up by one person. The end of what is closed only moves forward: the **cut**. Up to there the content and the order are fixed, and so is every outcome.

**Whose clock.** Each validator's own, and only for its own chain. A device's clock only dates what it writes. No service gives the time. An entry dated ahead of a validator's clock waits.

**Three answers, never two.** An entry is in, out or not decided. A device writes it again only when it is out, and never because time has passed.

**When a validator lies.** Two results can only come about if more than *L* validators sign histories that contradict each other, because any two groups that decide share more than *L* of them. Each such pair of signatures is a proof that anybody can check.

- *At once:* a replica that has the proof no longer counts that validator toward any number of votes (built). What it listed stays listed for the edge of a window (section 4).
- *Then:* the proof is an entry like any other. With it in the log, the validator is no longer enrolled, without anybody voting on it (design). A machine restored from a backup can do this without meaning to. So its owner can enrol again, with a new key, if the voters agree.
- *A deposit* that goes to those who were cheated is an option for validators who do not know one another (not designed). It has to lie where the liars do not decide, such as in another ledger, since so many could also keep the proof out of this one. Against that only the recovery of section 11 helps.
- **What cannot be proved** is silence, or saying "I did not see it". That can delay an entry or keep it out, and never makes two results.
- A validator that has signed stores first and sends afterwards, and never signs from a copy.

## 4. The edge of a window

**The gap today.** An entry comes just before its window closes. Half of the validators see it in time, half do not. Neither group is large enough, votes never change, and the entry stays undecided for good. Nothing after it becomes final. One dishonest author can do that on purpose.

**The rule** (after Dolev and Strong). Validators vote in rounds, one vote a round. **Nobody starts the next round before they have votes of this one from enough others to decide together with them,** and a round lasts at least as long as a message usually takes. A window closes 2 × (*L* + 1) rounds after a validator has passed its end. In the first two of these a validator still lists an entry if *one* other has listed it, in the next two if two others have, and so on. After the last nobody lists it any more.

- If an honest validator lists it before the last rounds, all others have its word in the next one, and list it too.
- In the last two it takes *L* + 1 listings, so one of them is an honest validator's, who told everybody.
- So at the end the honest ones have all listed it, or none has.
- **Every signed listing counts here, also one by a validator that shows two chains.** Otherwise a liar could take back its word by showing a second chain, and the last round would split the honest ones after all. It counts only as word on which others list something, never toward the number that lets an entry in.
- *Two* rounds for each liar, because validators can be one round apart.

**Why rounds and not the clock.** With steps by the clock, two validators cut off from each other for longer than all steps close one with the entry and one without it, and then nothing goes on, for good. That happened with two of three signers of an authority. With rounds a broken connection holds things up for as long as it lasts, and no longer. This goes for every domain and every kind of signer, not only for members who validate.

**What it promises.** Never two results, whatever happens. Every entry is decided if word between honest validators takes less than a round, or if just enough validators are left to decide and none of them lies or stops for good. *Not promised:* if more are left, and some are slower than a round, an entry can still stay undecided. And **a log that stands still from before stays so:** its votes are cast. It goes on when a missing signer comes back and votes, or by a recovery.

**With that, one honest validator is enough.** What a single one had in time is in, whatever the liars do. That is what makes it hard to censor: a device sends to several validators and needs one that is honest.

**How long until everything up to a time is closed:** `slackMs` + 2 × (*L* + 1) rounds + about one more. This always takes that long, also when nothing is contested, since nobody can know that nothing is. Calculated for a window of 3 s and rounds of 1 s, nothing measured:

| Validators | *L* | Closed after | The fast way (section 7) |
| --: | --: | --: | :-- |
| 3 | 0 | 6 s | one exchange |
| 4 | 1 | 8 s | only when all four vote and agree |
| 6 | 1 | 8 s | one exchange, with one missing or lying |
| 7 | 1 | 8 s | one exchange, with one missing or lying |
| 20 | 2 | 10 s | one exchange |
| 50 | 5 | 16 s | one exchange |
| 100 | 10 | 26 s | one exchange |
| 100 | 20 | 46 s | only with at most 19 missing or lying |
| 100 | 33 | 72 s | only when all vote and agree |

**Short rounds cost traffic.** Each validator signs once a round while something is undecided, so in a busy ledger all the time. Signatures alone, to each validator, a day (calculated):

| Validators | Rounds of 1 s | 5 s |
| --: | --: | --: |
| 4 | 1.1 GB | 0.2 GB |
| 20 | 5.7 GB | 1.1 GB |
| 100 | 29 GB | 5.7 GB |

So a large ledger takes longer rounds, and then the fast way matters more.

An entry can be known to be in long before that, as soon as enough have listed it. What takes the time is to know that nothing earlier comes any more.

**Checked by a model**, going through every order of events:

| Run | Honest, liars | Result |
| :-- | :-- | :-- |
| `EdgeOfWindow` | 5, 2, with 3 steps | One result, always decided, and one honest validator is enough |
| `-short`, `-none` | with one step too few, with none | Entries stay undecided |
| `-slow` | 3, 1, messages as late as you like | One result |
| `-slowstuck` | the same | Entries can stay undecided |
| `-liars` | 3, 2, with one reckoned | Two results. So *L* must not be too small |

It looks at one entry and one set of validators, and at steps by the clock, before they became rounds. The rounds were run at random instead, 1,500 times for each setting: with 3 honest and 1 lying, 5 and 2, 7 and 1, and with one or two signers gone and every connection broken for a while. Every entry was decided, and the same for everybody. Where validators did not wait for each other, entries stayed undecided. That the rule holds for any number is Dolev and Strong's argument, and not proved here in Lean yet.

## 5. Presence

**Saying so.** An enrolled member says for each period, an hour by default, that they validate in it. That is an entry like any other, one for each account however many devices it has. At the end of the period it runs out by itself.

**Who counts is settled before the period begins.** The entries must be in early enough that the window over them is closed by then. So the present settle who is present next, and everybody knows for each time whose votes count. It must not be the coming ones who settle it: then two halves of a split network could each settle themselves (`Presence-next`).

**Those who do nothing drop out.** To renew takes the signatures of *L* + 1 others who are present, each saying "this one has answered me in this period".

- *A lazy one* finds only liars to sign, and those are too few.
- *An honest one* cannot be pushed out. The liars refuse, but the honest ones sign, and by section 4 one honest validator is enough to get the renewal in.
- *Whoever admits members cannot take the ledger over with them.* Of those who enrolled less than `noticeMs` ago, no more than *L* count at once, the oldest first. So many who are let in together count one after another, or after the time in which the others can object.
- *Somebody whose key was stolen can be stopped at once,* and nobody gains by stopping others. A stopped validator's votes no longer count, but the number needed stays the same until the period ends. In the next one it is not present. It stays among the enrolled, by whom *L* is counted, until taking it out has waited `noticeMs`. At worst nothing goes on: with 100 enrolled and *L* = 10 that takes more than 44 stopped or missing within one period, or fewer than 31 left for the next. With 20 and 2 it is 8 and 7, with 6 and 1 it is 2 and 4.
- *It is cheap.* Each validator signs one list a period of all who answered it, and whoever is on *L* + 1 lists is renewed. With 100 validators and an hour that is about 8 MB a day (calculated).
- Whoever drops out loses nothing but the period. They sign up again for the next one, with nobody's help but an invitation's.

**How many must be there.** The liars are always awake. So *L* counts by those **enrolled**, not by those present: of 100 enrolled with *L* = 20, all 20 may still be there when 40 have gone home. Then 41 of the 61 present are needed. **A period needs more than 3 × *L* present.** Below that nothing becomes final until more come back, and nothing false does either.

| *L*, of those enrolled | Present must be |
| :-- | :-- |
| one tenth | more than 30 % |
| one fifth | more than 60 % |
| just under a third | nearly all |

So a small *L* lets many sleep, and a large one stands more liars. **Open: the default.** Proposed is one tenth, because the fast way of section 7 needs it.

If too few are present when a period ends, the last ones who counted go on counting until a next set is settled. If they are gone for good, only the recovery of section 11 helps.

**Checked by a model:** 3 honest, 1 liar, two periods, any split of the network, one history (`Presence`). With a quorum that does not reckon with liars there are two (`-plain`). It does not cover *L* + 1 signatures for a renewal.

**Built, not wired:** the rule of section 4 and the one for who is present, as pure functions in Chronolog (branch `member-votes`: `nextRound`, `mayList`, `closesThrough`, `presentSegments`). At least one liar is reckoned with from four enrolled on. With three or fewer it is none, and then one signer with two chains can split the others: that is a setting for people who trust each other.

**How a new device learns who signs now,** without going through every period (design, by reasoning). At most *L* of those enrolled lie. So a device that knows the enrolled of some earlier time believes a later root of the authority if *L* + 1 of them signed it, and that root says who is enrolled and present now. With 100 enrolled and *L* = 10 that is 11 signatures, or 36 KB. **Such a jump may be at most `noticeMs` long,** since those who left may lose or sell their keys. For longer ones as many signatures are needed as decide. Where validators lock a deposit, the jump has to be shorter than the time for which it stays locked. Whoever leaves deletes the seat key once the last votes they owe are given. It signs votes only, so nothing is lost with it. An invitation or a link names a recent root, so that one jump is enough.

## 6. Shards

Up to some hundred present, everybody signs for everything. Beyond that a drawn part decides about each entry.

- **The entry goes to the shard of each topic it writes** (Spec 14 §7), above all the payer's, so two payments of the same money always meet.
- **A shard only decides in or out.** Every device works out the whole ledger, so no shard can make money.
- *If a shard cannot decide*, all who are present do. That happens when too many of those drawn are liars or silent.
- *If more of those drawn lie than the shard reckons with*, two results are possible. So a shard has to be large enough that this never happens.

With 1,000 present, of whom 200 lie (calculated):

| Drawn | Liars reckoned with | Needed for "in" | Chance of two results, each draw | Chance that all must decide |
| --: | --: | --: | --: | --: |
| 80 | 39 | 60 | 3 in 10 billion | 1 in 10 |
| 100 | 49 | 75 | 1 in a trillion | 1 in 13 |
| 150 | 67 | 109 | 1 in 100 trillion | 1 in 150 |

With 300 liars nearly every shard would have to ask everybody.

**Shards spread work, and they do not save time.** The steps of section 4 count by the liars reckoned with. For 150 drawn those are 136 rounds, against 402 if all 1,000 sign. A group of 100 with 20 liars needs 42 without shards.

**The draw.** It is made anew for each period, after the list of those present is closed, so nobody can choose accounts to fit it. Its seed must not be anybody's to choose:

- *A hash of the last final state* will not do: whoever writes the last entry tries until it suits.
- *Everybody reveals a number they fixed before* will not do either. Whoever sees the others' first can keep theirs back, and *m* liars have up to 2 to the power of *m* outcomes to choose from. Against that, one in 100 trillion is nothing.
- **Proposed:** the validators drawn last time each fix a number and split it among one another, as in section 9, so that *L* + 1 of them can open it. It is opened after the list is closed. Nobody can keep a number back, and one honest one is enough. This has neither been modelled nor proved.

**Readers outside need not know any of this.** The root at the cut is signed by a quorum of all who are present, or by fixed signers whom the domain's record names. The second is the default for vaults, other logs and services, who then have no changing list to follow.

## 7. When a payment is final

By account, by the rule of Spec 14 §6: the window is closed for the payer, and the balance that is final covers this and all their earlier payments. An app shows a payment at once, as *under way*, and as *paid* when it is final. A ledger for money sets `slackMs` to a few seconds. What was written offline for longer is dated anew.

### The fast way, for everything

What takes the time in section 4 is to be sure that nothing earlier comes any more, for the whole ledger. But an entry only has to know that **for the topics it writes**. So validators sign a history for each topic, and a topic's history can be final long before its window closes.

1. **A validator signs what comes next in a topic, and only adds to the end.** An entry goes in if its date is after the last one in that history. One with an earlier date that comes afterwards does not go in any more, and its author dates it anew.
2. **More than (*n* + 3*L*) ÷ 2** validators with the same history up to an entry make it final at once. That is one exchange of messages.
3. *If they do not agree on what comes next*, because two entries came at the same moment or somebody signed two, there is a second round. Each validator says how it voted for this place, or that it did not, and these votes are handed on by the rounds of section 4. Then all honest validators see the same ones, and all vote for the same entry: the one that may be final already, or else the one with the earlier date. The same number of votes as in step 2 decides.
4. An entry that writes several topics counts only when it is final in each of them.
5. **An entry that reads something others can change, in a topic it does not write, does not go the fast way.** It has no place there, so one with an earlier date could still change what it read. It waits until that topic is closed up to its date. What never changes, such as a program or an asset's definition, does not count.
6. **Votes count only among those who vote for the same stretch.** Each names its start. Where the validators have changed in between, an entry dated after the change gets no fast vote before the cut has closed the time before it. Otherwise two entries for one place could each become final with a set of its own.
7. **Whoever voted for one entry never lists the other for the same place** at the cut.

The order stays that of the authors' times, in each topic. Nobody proposes and nobody leads.

| | How fast |
|---|---|
| A payment, or anything only one person does with their own things | One exchange. Two entries at one moment happen only if the person sends them from two devices, or cheats |
| Paying in | Nothing to wait for: it is an add, and is final with the payer's side |
| A contract few people use | One exchange, unless two use it at the same moment |
| A contract many use at once | Validators wait a moment before they sign, so that the dates sort the entries. If they still differ, step 3 |
| An entry over several topics | As fast as the slowest of them |
| The second round | As many rounds as in section 4, without the wait for late entries, and for this topic alone |
| A refusal for lack of money, a change of the rules, who is present next | Not faster. These depend on everything up to their time |

Whoever signs two entries for the same place only holds up their own topic.

**Two kinds of chain work together.** Each device signs a chain of its own entries (Spec 14 §4.1), so a gap shows, and so does a second continuation. A validator lets in only one entry after another in such a chain, and only when it has the ones before. The validators' histories of a topic then settle what the chains cannot: which of two continuations counts, and what comes first when two devices or two people act on the same thing.

**It needs *n* > 5 × *L*** to work without the liars' help, because the honest votes alone must be enough. So with one liar it takes six validators. Four or five can do it only when all of them vote and agree. Otherwise nothing false happens, and section 4 decides. With *L* a tenth of those enrolled, more than half must be present. With a fifth it hardly ever works. **That speaks for a tenth as the default.**

**In shards** the same holds for those drawn. With 1,000 present, of whom 100 lie, a shard of 300 that reckons with 59 has more liars than that about 5 times in 100 billion draws (calculated). With 200 liars it does not work, and shards decide by section 4.

| Run of `formal/tla/OnePlace.tla` | Honest, liars | Result |
| :-- | :-- | :-- |
| `OnePlace` | 5, 1, five votes, three rounds | Never two entries for one place, however late messages are |
| `-timely` | 5, 1, votes handed on before the second round | Never two, and the second round always decides |
| `-late` | 5, 1, votes not handed on | The second round may decide nothing |
| `-quorum` | with the ordinary quorum of four votes | Two |
| `-blind` | whoever picks does not look at the votes | Two |
| `-liars` | 4, 2, with one reckoned | Two |

The model looks at one place in one topic and two entries that both want it.

**The fast way and the cut always say the same.** The number of votes that makes an entry final leaves too few for any other in the same place to get in at the cut:

| Run of `formal/tla/FastAndCut.tla` | Honest, liars | Result |
| :-- | :-- | :-- |
| `FastAndCut`, `-even` | 6 and 1, 5 and 1 | If one is final, the other is neither final nor in. The second round keeps to it |
| `-change` | 5 and 1, then 5 others and 1 | The same over a change of the validators |
| `-both` | validators list the second entry as well | Both |
| `-later` | the second round picks the later of two that may be final | It contradicts what somebody relies on |
| `-early` | the new validators vote before the cut has closed the time before | Both |

A calculation finds the same counts right for every size up to 399 with up to 39 liars.

**A change of the rules that is waiting** (Spec 12) can be withdrawn until it takes effect. So nothing dated from that moment on is final before the authority is closed up to it. In the main path the cut never passes the authority's. The fast way has to wait there too, but only while a change is waiting whose time comes before the entry's date.

**A change that nobody has seen yet** is the harder case: whoever does not know of it cannot wait for it. So it goes by how far the authority is closed. If that is up to *Fa*, any change still unknown is dated later, and takes effect more than the window and `noticeMs` after *Fa*. **So an entry dated *t* is final only once *t* ≤ *Fa* + window + `noticeMs`.** This holds for every way of finality, the fast one included. Two things follow:

- *The authority must be closed again and again, also when nothing happens in it,* at least once in each `noticeMs`, or all payments wait. With 14 days that is a vote now and then. With `noticeMs` 0 the fast way is hardly faster than the cut.
- *It covers only what waits.* Whatever the authority does at once must not be able to change the outcome of an entry in the ledger. That is why a ban does not count there, and nobody can withdraw an entry.

**Still open**

- *If messages take longer than a round,* the second round may decide nothing. Further rounds then follow by the same rule, and never give a second result, but nobody can say how many.
- *How topics hang together:* an entry that is final in one topic and out in another holds up whatever comes after it in the first. It has to be shown that this can never go round in a circle.
- *A new device* that starts at the cut needs what each topic's history was there, or it cannot check the first vote after it. So the digest of each topic's history has to stand in the state.
- *How long to wait* in a topic many use, and what it costs to sign many histories. One signature can cover all of a validator's topics.

## 8. Option: an agreed order

`consensus` puts a ledger on Chronolog's lane for agreed batches: members propose batches in turn and vote, with more than two thirds of the weight. A payment is final with its batch, about a second after the members have it. It suits a small committee that is always on. It has no presence and no shards, and stands still when a third is away. This section is about what a batch must contain.

**The gap.** The proposer changes with each height, so one dishonest member delays an entry by a height. But nothing obliges the others to put in what they have seen, and nobody could tell that it was left out on purpose.

**The rule**

1. When a member precommits the batch at height *h*, it also signs the hash of a **list**: entries it has held for a while and that are in no batch up to *h*. The list goes with the vote, and into the member's journal before it is signed.
2. The batch at *h* + 1 names, by hash in its header, the certificate of *h* that its proposer holds. The proposal carries that certificate and its lists.
3. An entry named by members of **more than a third of the weight** of the committee that signed *h* is *demanded*, also when another committee orders *h* + 1. A batch that lacks a demanded entry is invalid, and no honest member votes for it. The next proposer has its turn.

Whether a batch is valid follows from the batch and the chain alone. What else a voter has seen does not matter, so honest members never disagree about a batch for this reason. The certificate's hash is in the header because one digest must have one verdict: otherwise a proposer could send one batch with two certificates, and the members would judge it differently.

**Why a third**

- *Nothing invented is demanded* (`demanded_is_held`). Dishonest members weigh less than a third, so one who named it is honest and has it. A proposer can always fetch it. If a single name were enough, one liar could name something that does not exist, and the ledger would stop.
- *Nothing the honest hold is missed* (`held_is_demanded`). A certificate has more than two thirds of the weight, so more than a third of it is honest, whichever members signed. If it took two thirds to demand an entry, a dishonest proposer could pick a certificate that lacks a name.

**What a person gets.** Once every honest member holds an entry, it is in the batch after the next certificate, whoever proposes. A device therefore sends to several members and not to one, and members pass on what they get.

**What counts as an entry.** Only what every member judges alike, from the entry and the chain up to *h*, can be demanded. Not an entry: a false signature, a repeat, one that has run out at the time of batch *h*, one that names a batch as seen which is not in this chain, a change of seats without its signatures. Everything else is ordered, and refused when it runs if it breaks a rule. *Included* never means *accepted*: the outcome stands beside the entry, for all to see.

**No excuses**

- *A withdrawal* is none (spec 09, section 3).
- *The date.* A batch dated before a demanded entry is invalid. An honest member lists nothing its own clock says is not due. Running out is judged by batch *h*, so a proposer that dates *h* + 1 late cannot drop an entry. It can make it run out, but only within the time a batch may be ahead of the members' clocks (2 s), and the entry then stands in the batch as run out at that time.
- *A full batch.* A list is limited three ways, for the whole log together: in entries, in bytes, and in steps of work, counted by the most each entry may spend. What is demanded is at most three times each limit (`demanded_fit`, for any of the three), and a batch has room for three lists by every measure. Otherwise large or expensive entries could demand a batch that nobody may make, and the ledger would stand still. One entry fits on a list by itself, or it is no entry. Today a batch holds 4,096 entries, so a list can hold 1,024.
- *A flood.* A list holds each person's oldest entry before anybody's second. Let *k* be how many entries of the largest size fit on a list. With no more people than *k* everybody's oldest is on every honest list. With more, turns go round: the accounts of the log in a fixed order, starting at place *h*·*k*. Every member knows that order from the chain, and nobody can choose it. With *n* accounts everybody has a sure place at least once in *n*/*k* heights, rounded up. An open network cannot promise that, since one person there can be a thousand. A ledger open to the public has both: half of a list is for the members' turns, half for the turns of all other accounts, where a flood is held back only by what an account costs.

**When the proposer lacks a demanded entry.** An honest member that named it has it and sends it on request, and members pass on what they get anyway.

- A member lists only what it has held for longer than passing on normally takes, so the others usually have it too.
- The next proposer learns of the lists with the votes and starts fetching then. If it cannot propose in time, the round passes to the next one, as today when a batch waits for its facts. Each round waits longer than the one before, so a slow link costs rounds and not the ledger. A lost round is held against nobody.
- When the committee changes after *h*, the members that signed *h* stay reachable until *h* + 1 is certified: an entry they named may be held by them alone.
- One entry sent late to a single member is not demanded, since it takes more than a third. Liars can name it with that one honest member. That costs a fetch from this member, once, and no payment is lost by it.

**Certificates and restarts**

- Two members may hold different certificates of *h*. The header says which one counts, and a proposal carries it with its lists. A voter without them does not vote yet. Any certificate serves, by `held_is_demanded`.
- Two precommits of one member for the same batch with different lists do not split the ledger, since they vote for the same batch. A certificate counts a member once. It is still a fault that can be shown, and a member that restarts repeats the list from its journal.
- The first batch after the start, or after a recovery, has no certificate before it, and nothing is demanded. A single orderer has no lists.

**What it costs.** No signature and no message more: the list's hash is part of the vote. A certificate grows by 32 bytes a signer. A proposal carries the certificate, about 10 KB with four members. A member lists only what it has held for longer than a batch normally takes, so with honest proposers the lists are empty.

**What it does not do**

- It does not help an entry that reached only some honest members.
- It sets no order within a batch. A proposer still sees an open payment and can put its own first. That is section 9.
- It holds for as long as less than a third lie. Beyond that they can also stop the ledger.

It holds for the authority's acts as well, once they stand in the same order (spec 09, section 3): the removal of a dishonest member cannot be left out either. An act that has gone stale is an entry too, ordered and refused.

## 9. Option: entries ordered while sealed

Forced inclusion protects an entry whoever sends it. Sealing hides what it says until its place is fixed, so nobody can hold it back for its content or place an entry of their own before it.

1. The sender seals the entry under a fresh key. It splits the key so that shares of more than a third of the weight open it, and seals each share to one voter's ML-KEM key. The entry shows the sender, a hash for each share and an end time.
2. The committee orders the sealed entry like any other.
3. When its batch is certified, each voter publishes its share. More than a third is enough, and the honest ones suffice. Any replica opens the entry and runs it at its place.

**A dishonest sender** may deal shares that do not fit together, so that different replicas open different things. So everything (key, shares, their hashes) is derived from one seed. Whoever has enough shares makes them all again and compares the hashes. If one differs, the entry is refused, and since the hashes are fixed when it is ordered, everybody comes to the same answer whichever shares they used. This is an argument and not a proof yet.

**When the committee changes.** A sealed entry names the committee its shares are sealed to, and is an entry only in a batch which that committee orders. A new seat key makes a new committee. So a sealed entry that was not placed before a change is void, nobody opens it, and the sender's device seals it again for the new one. This is the one case where a demanded entry may be left out of *h* + 1. The old members keep the keys that open shares until *h* + 1 is certified and then delete them, so that a key stolen later opens nothing older.

**Who can open one**

- The sender, and **any members of more than a third of the weight together, as early as they like**. The ledger cannot prevent or see that. It is the same assumption the whole committee rests on.
- After the batch: everybody.
- If voters of two thirds or more withhold their shares, an entry stays shut. Those voters could already stop the ledger.

**What it still shows**: who sent it, when, about how long it is (less if it is padded), and when it runs out.

**The price**

- About 1.2 KB a voter and entry.
- A batch names the state after the one before. So after a batch with sealed entries nobody can vote until its shares are there and opened: one more hop for each such batch, some 50 ms where a hop takes that, and not only for the sealed entries' own results.
- One person could make every batch wait that hop, with good entries as well as with bad ones. So sealed entries are placed only in every *m*-th batch, by height (say one a second), and the batches between never wait. Senders share the room in those batches by the same turns.
- An entry whose shares do not fit together takes up its room and its hop, and everybody sees who sent it. The chain then takes no sealed entry from that account for a set number of heights.
- Acts of the authority are never sealed: they stand first and are judged by their place.

A ledger chooses this for itself. For a household's ledger it is not worth it. For an auction, a vote or a market it is.

## 10. Being there

Phones sleep, and in this design they may: whoever is not present simply does not count in that period. Writing, reading and passing on entries never wait for presence. The usual validator is a small process on a machine that stays on, but a laptop that is open for an afternoon can take part as well.

A certificate grows with the signers: about 9 KB with 4, 30 KB with 13, 220 KB with 100. Statements are signed by each validator for itself, so a device that follows the ledger checks one signature for each validator and interval. With 100 validators that sign every half second, that is 200 checks a second and too much for a phone. **So phones follow the signed root of section 6**, and only those who validate or want to check everything read the chains. How often to sign in large groups has to be measured.

## 11. When too many are gone or refuse

Then those present cannot settle who comes next. The people can, by a recovery (spec 09, section 4). *The recovery quorum is more than two thirds of the accounts the authority names for it, each signing with its recovery key. That is never a key that signs batches.* In a ledger run by its members these accounts are the voters themselves, as the state at the recovery's head names them.

- **Taking a seat names both keys**, the seat key and the recovery key, so that the second is there before anything goes wrong. It belongs somewhere else than the machine that votes.
- A recovery key is named and replaced under the same protection as a seat key: by the account's own earlier key after a wait, or by the voters, and never by an attested sign-in.

If a third of the seats have died, all the people are still there. If a third of the *people* refuse, there is no quorum above two thirds either. The rest can go on as a ledger of their own from a head they agree on, and each vault and page chooses which one it follows.

## 12. Order of work

| | What | Where | Needs |
| :-- | :-- | :-- | :-- |
| 0 | Votes as ordinary entries (section 2), in place of `AnchorStatement` | Chronolog | The signed format of 0.4.0 |
| 1 | The rounds of section 4, in what a validator signs and in what decides | Chronolog's program for validators | Nothing. It mends a fault that is there today |
| 2 | Enrolled and present, periods, renewal with *L* + 1 signatures | Chronolog's authority: who signs at which time is there already | 1 |
| 3 | One vote an account, seat keys | Chronolog's authority, ledger profile | 2 |
| 4 | A preset `members` in the ledger, and the page: who is present, what is under way, what was left out | Ledger | 2 |
| 5 | Final by account | Ledger and Chronolog's fold | Spec 14 |
| 6 | The fast way of section 7, once its open points are settled | Chronolog's program for validators | 2, Spec 14 |
| 7 | Shards | Chronolog | 2, 5, and a proof of the draw |
| 8 | For the option: lists in votes, sealed entries | Chronolog | Spec 09's header |

**Tests that must exist for 1 and 2:** an entry shown to half of the validators in the last moment; liars that hand on an entry one after the other, each in the last moment of a step; a network split longer than all steps; a clock that is wrong by more than a step; a validator that restarts in the middle of a step; liars who refuse to renew an honest one; a lazy one whom the liars vouch for; a period at whose end too few are left.

**To be proved in Lean:** the two quorums always share an honest validator, for any weights; what section 4 promises, for any number of validators; the period's list is the same for everybody.
