# A ledger run by its own members

> What of this is still to be built, and what is off the list: [28 §8](28-WHAT-IS-LEFT-TO-BUILD.md).

Status: design for review, 23 December 2026. The main path is sections 3 to 7: members who are present decide, in the order of the authors' times. An agreed order (sections 8 and 9) stays as an option.

| Part | State |
| :-- | :-- |
| Signed chains, and closings that come by themselves (Chronolog's anchors, `members({ committee })` in `packages/runtime/src/profiles.ts`) | Built |
| Voters govern the log, and no owner alone (`packages/runtime/src/voters.ts`) | Built |
| In or out by topic, in one exchange (section 3) | Built. A ledger uses it with the preset `members` (`packages/runtime/src/profiles.ts`). In its tests (`members.test.ts`, five and six devices on one machine) a payment counts after one vote of each, money spent on two devices at once is paid once, an escrow is settled like a payment, and a new device comes to the same state from the entries alone. A model of several topics and the Lean go with it |
| What settles a disagreement (one chain of settlements for each group, by Malachite) | Built and running (`place-voter.ts`) |
| Presence that runs out (section 5) | Built, without a service (Chronolog's `signers: { present }`, `member-draw.ts`, `member-call.ts`), and part of the preset (`oneLiarIn` default 20, counted among enrolled devices active in the last 7 days; optional `groups`). Devices stand once (`stands`) with a hash chain and show a 32-byte number at the call over links or the relay; `present` carries one bit per asked device and the openers' numbers. Checked in TLA+ (`formal/tla/Presence.tla`) |
| Groups and the draw | Built and running in sessions in Chronolog, without a service (`member-draw.ts`, `member-groups.ts`), asking at most 2,048 people per period and cutting those present into topic groups. Who may open a number is checked in TLA+ (`formal/tla/Draw.tla`), the counts are calculated. One device reading the votes of 1,000 members on 1,000 open topics takes 0.5 ms a vote |
| Votes by tag, to the own group only (section 6) | Built in Chronolog (`log-session-tags.ts`), over links and, for whom none leads to, the service's relay. From 16 voters on, both place votes and time closings travel by 16-byte tag with one signed vote per hour standing for all of them (57 kB vs 1,055 kB per closing at 100 voters) |
| Final by account | Built: a payment *lasts* after about one exchange (`LedgerSession.lasts`, [14-TOPICS.md](14-TOPICS.md) §6) |
| Option: agreement on batches (`agreed`, Malachite in Chronolog) | Built |
| Option: what the next batch must contain, entries ordered while sealed | Design. The counting is proven (`formal/lean/ChronologLedger/Inclusion.lean`), the rule is checked in small committees (`formal/tla/ForcedInclusion.tla`) |

**Who votes and who governs are two things in the preset.** Everybody enrolled votes, and nobody lists them. The rules and the program are changed by more than two thirds of the *governors*, a list that the log names at its start and that has nothing to do with the voters. How a proposal passes is a replaceable program of the log's authority (built in Chronolog 0.4.0, `authority-decides.ts` / `chronolog/governance`), which can itself be replaced under its own terms so a log can move from a fixed governor list to any democratic process without building anything special in the ledger. Who comes in is a third thing. The log names whoever *confirms* accounts, and they let people in with nobody else asked (`confirms`, `letIn`; built and tested). They sign which account a device belongs to and that it is invited, and can do nothing else. All devices of an account have one vote. Each of them may let in a set number of accounts until a set day, and for more the governors invite anew: otherwise whoever confirms accounts could make people up until they are most of the voters. **Not yet possible:** to name somebody else who confirms, after the log has begun. Chronolog keeps their keys in the genesis (`trustedIssuers`). Until that is a rule the governors can change, a lost key means that they let each account in themselves.

## 1. What it is for

The people a ledger belongs to run it. Nobody outside is trusted, and nobody inside alone. Membership is controlled, so there is no need for stakes or mining to keep out invented voters. That gives three things an open network does not have:

- **A person can have one vote**, because the log says who is a person here. *Where people act under names that nobody can connect with them* (the user's wish, 2026-12-23; being worked out), a voter's place still counts for each person and not for each name: it takes a mark that comes out of the proof and is the same for good. Otherwise somebody with N names has N votes, and one who was struck off comes back under the next.
- **Room can be shared out by person**, so a flood by one takes nothing from another.
- **Members who cheat are known** and can be put out.

**In short.** Every entry carries its author's time, and that time decides the order. Nobody votes on the order. The members who are present vote on what comes next in each topic, and closings say up to when all is settled. From that follows for each entry whether it is **in** or **out**, as a rule after one exchange of messages. Whoever wants to take part says so, and that runs out unless it is renewed.

**Words.** *Enrolled* are the members who want to validate. *Present* are those of them who count in a period. *L* is the most who may lie, a share of all who are enrolled. *Honest* means: follows the rules on this page.

| | What still holds |
| :-- | :-- |
| At most *L* lie, messages arrive in time | Everything: one result, every entry decided in a limited time, and the liars cannot keep out an entry that the honest ones hold |
| At most *L* lie, messages arrive late or the network is split | One result. What is not decided stays open until messages arrive again, and what would have been in can be out |
| Too few are present | One result. Nothing new becomes final |
| More than *L* lie together | Two replicas may settle different things. When they meet, both can prove who signed twice |

## 2. Who votes, and who decides that

**Built: the voters govern.** Until now the owner of a log could name another committee alone, and so replace the ledger's members or the program itself. In a ledger under `consensus` or `market` the act that binds the ledger also hands the log to its voters. From then on more than two thirds of them must agree to

- another committee, other rules, more or fewer voters (`govern`);
- another program, or another ledger whose word a vault goes by (`bind`);
- who enters the log, who is put out, and who gets or loses any right, also the one to write (`admit`);
- banning a member, or hiding what an entry says (`moderate`);
- freezing any of this for good (`seal`).

Whoever held the right to put out, silence or ban a member alone could stop that member's payments.

These are two rules of the log at `/` (Chronolog's `docs/AUTHORITY_MODEL.md` §2.7), each met by as many of the log's signers as a step takes: one about `bind`, `govern` and `seal`, which waits ([Spec 12 §4](12-CHANGING-THE-PROGRAM.md)), and one about `admit` and `moderate`, which doesn't. Giving somebody a word takes the rule about that word too.

One voter proposes, the others endorse, and the one who completes the number puts it into force (`LedgerSession.propose`, `endorse`). `changeVoters` gives the acts for a new set of voters, so that voters, number and committee change together. Several devices of one account count once. The voters are named as device keys, so a host that attests a device of its own for somebody's account adds no voter.

`voters.test.ts` tries each of these as the owner. What is left to them, and why it stops no payment:

| Left | Why |
| :-- | :-- |
| `read`: roles that only read, or also deliver keys | Who writes keeps `read` through the role that writes. It cannot be gated, since every member needs it for its own name and keys |
| `courier`: starting a key epoch | Only private domains have keys, and the ledger's is not one. A private ledger must first answer how one courier is kept from starting a key and giving it to nobody |
| `anchor`: signing finality | Counts only where a domain names owners as its signers. The ledger and the authority name the members (under `members({ committee })`, `members({ first, governors })`, and `agreed`, while unrelated domains on the log stay with the owners) |
| `decide`: vouching for an execution | Lets a replica skip a computation. Replicas of the ledger run every payment themselves |
| Proposing something | Anybody who belongs to the log may. It takes up room that proposals of people without a vote share, and changes nothing |
| Its own account and key | It pays like anybody else, and the voters cannot remove the creator's key |

- *A newcomer* joins by an invitation the voters agreed to, and pays (tested). Nobody has to agree again.
- *A flood* is not met by banning, which now takes the voters. A host limits what it takes in per key, and members share out the room by person (section 8).
- *Nobody can withdraw an entry,* neither its author nor the voters: Chronolog refuses that in a domain with an order. Its content can be hidden, and its outcome stays.

Limits of what is built:

- The number needed can be 64 at most (Chronolog), so a ledger can have 95 voters.
- To admit a newcomer takes the voters too. An invitation they agree to once can admit many. That suits a ledger of people who know each other. **A ledger open to the public** takes spec 09's rule instead, once that is built: a valid payment by the holder of an account enters without its sender belonging to the log. The voters then decide only about voters, rules and programs.
- If too many voters have lost their keys, nobody can change anything, for good. **So a ledger that holds anything real needs the step of section 11 first.** An owner who wants to keep that power passes `voters: []`, and then the members must trust the owner.
- The votes that *order* still go by listed keys and weights, and nothing yet makes these the same people as the voters.

**Design: one vote an account.** A person listed with three devices has three votes today.

- **A voter is an account**, with weight 1. Other weights stay possible and are shown.
- **One seat key an account**, named by the person. It can belong to a phone, a computer at home or a rented server. It signs votes only: it spends nothing and changes no roles. It must keep its journal, so it is never on two machines, and a lost journal takes a new key.
- **A change of seats** is a step of the log (spec 09 §4), signed by more than two thirds of the accounts, and each new seat has signed a trial text first. Those it replaces aren't asked. **A step that changes *who decides* also needs a yes from more than two thirds of the next list and from each new account,** where nobody stands above them. Otherwise, of *a*, *b*, *c*, *d* with *d* asleep, *a* leaves, all three that remain are needed, and the log is stuck for good (`formal/tla/SeatChange.tla`). Those who leave needn't sign.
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
- **No vote covers entries from both sides of a change of the rules** (Spec 12). The closing stops at the change and names the root under the old program, and the next stretch starts from it. So there is a signed state directly before the change, also in a ledger where nothing happens.
- **In domains where histories do not fit** (section 4) a vote also has `closed`: everything dated up to *T* that I will ever list, I have listed. Whoever counts needs no clock and no round, only that and the listings. What the same validator lists later in its chain and dated up to *T* never lets anything in.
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
- A vote names the last votes of the others by id, so that a lost signer can be removed.

*Turned down: unsigned votes over direct links.* They would save most of the traffic, but whoever is shown two different stories could prove it to nobody.

### What signed histories rule out

A vote is about a place in a topic's history (section 3), and two entries for one place exclude each other:

1. **Within one history a second one is impossible.** The program refuses it, on every device alike. It never counts.
2. **Two different histories contradict each other visibly:** two votes with the same one before them. From there on that validator counts toward no number of votes.
3. **They meet quickly,** since each vote names the last ones of the others.
4. **For large sums there is a confirmation.** The payee waits for one more exchange and then for the same number of validators to say "I have seen these votes, and nothing that contradicts them". Then a double spend needs more than *L* liars *and* honest validators who cannot reach each other for that time. Without it, more than *L* liars are enough. (By reasoning. No model covers it yet.)

What cannot be excluded is that somebody signs two histories and shows each to somebody else. No signature prevents that. The number of votes does, up to *L* liars, and above that there is proof against each of them.

## 3. In or out

*The rules by which a member names an entry or doesn't yet stand one by one in Chronolog's `docs/WHAT_COMES_NEXT.md` (branch `joined`), each with its reason, its model or search, and its test. This section says what they are for.*

**Validators vote on what comes next in each topic.** A *place* is a topic and all of its history so far. An entry has a place in every topic it writes, and none in those it only adds to (Spec 14 §3). With *n* validators, of whom *L* may lie:

1. **One exchange.** Each validator names the earliest entry it holds that can come next there. **More than (*n* + 3*L*) ÷ 2** votes for the same one make it final. Votes go on being counted as they arrive.
2. **If they do not agree,** the same validators settle what is open with Malachite, which Chronolog has already (a protocol of Tendermint's kind: whoever proposes changes with each try). Its messages are votes like the others (section 2): ordinary entries in the validator's chain, so a second answer to the same question shows there too.
   - **One settlement after another, each for all places that are open,** and not one for each place. A proposal names a vote of each of *n* − *L* validators, and with it that validator's chain up to there, and the places it settles. In each of these all *n* − *L* have to have a word, and the words leave no choice: it is the entry with more than half of them, or else the first one named that can come next, in the order of item 7. With a choice, a lying proposer could take a later entry and put out the earlier ones. A place it leaves out is settled by the next.
   - *Why all at once:* with four members of whom one may lie, one exchange takes all four. While one of them sleeps, every payment needs this step, and every topic at every closing does. One agreement for each would be thousands. So they share one, and a payment then waits for the one under way and its own.
   - *Whether an entry's date has come* is judged by the dates of the votes named: more than *L* of them have to be late enough, so at least one honest clock was. So everybody comes to the same, whenever they look.
3. **What can come next** is an entry that writes the topic and is dated after the last one in its history, by date and then id. A vote for anything else counts as one for none.
4. **It must also have a right to write there,** judged from the topic's own state at that place: signed by its key, or for an account by its members or after the wait that it set itself (Spec 13 §1), or money set aside that is due, taken by whoever its terms let ([17-LAWS.md](17-LAWS.md) §2). Each of these others is limited in how often it can come, and an asset's freezer is none of them (Spec 13 §6.2). In a contract's topic everybody may. Otherwise a stranger could name somebody's account in an entry that is refused when it runs, but has taken the place of a real payment. Whoever lacks what this takes does not vote yet, and asks for it. **Entries that nobody here can judge hold up the others for one wait, however many come.** It counts from the arrival of that entry which can be judged and has been here longest. Counted anew for each, or from the arrival of the one that would be named now, somebody could stop a topic for good with a small entry a second, each dated earlier. (`HeldUp.tla`, ac23: no way past that in 602,836 states, and both other ways of counting fail.)
5. **In a topic that is not the signer's own, an entry can come next only once it is final in the own topics of all who signed it.** Every signer's topic is written anyway. So a device is judged where its removal would stand, and garbage costs its sender a number of a valid device. **After those come the accounts with a program that it asks, by their ids, and then all that it gives from, together.** Each judges with what is final in those before it, so an entry that can't go through gets no place in another's topic.
6. **When a validator votes.** At once for what the account's own devices signed. For everything else only when its own clock is past the entry's date by a wait, and never counted from its arrival: long enough for a message, one exchange, another message and twice the difference of the clocks, about 1.1 s with messages of 300 ms and clocks 100 ms apart (calculated). So the dates sort the entries, nobody overtakes an owner, and an entry over two topics comes in time in the second. A contract may name a shorter wait in its record, and then more entries come too late there.
   - **An entry that takes from one account that others act on gets votes at once.** Only an earlier dated one that a member has named in its signer's topic, and that is still being decided there, is waited for, up to 0.3 s and once for each place. A purchase is then final in 0.3 to 0.4 s and not in 1.2 to 1.4 (reckoned by ac23, 100 ms a message). Of two buyers within a second, the one who reaches the voters first usually gets it. *Neither this nor the date protects a single thing* from somebody who sees a purchase and buys it first ([17-LAWS.md](17-LAWS.md) §2).
   - **Where a right passes from one to another on a day, the new one waits.** An entry that an owner or anybody else may make only from that day on gets votes once the closing that covers the day is final. That takes a few seconds and needs no number of its own. *So the day ends with that closing and not at midnight sharp:* an entry can be dated back, and for about a second after the end somebody can still pay. Otherwise a borrower who pays in the last second loses the pledge to a lender whose entry travels faster. The wait of 1.1 s alone would be too short, since the borrower's payment has to be final in their own topic first. *For that a member also leaves a topic out of a closing* while it holds an entry dated up to *T* for it that is still being decided in its signer's topic and that it could judge there. Without the last words, one that nobody can judge would stop the closing for good. In a quiet ledger nobody closes by itself, so whoever waits for the day asks for it. (`TopicPlaces.tla`, ac23.)
   - Entries that take from several accounts wait as before. *A purse and its pass (Spec 13 §4) don't count as such.* Only whoever has the person's keys can use them, so they are settled first, like a signer's own topic, and a hidden purchase is as quick as any. With votes at once, somebody with 20 of them could hold up an owner for 22 to 25 s (the same search).
7. **A change of who may write comes before every other entry,** and one by two keys before one by a single key; only then the date decides. *An ordinary entry may be dated up to now, or right after the last one in that topic.* Otherwise a proposal dated 5 s ahead would make the payment behind it wait those 5 s. A change by one key may be dated up to 5 s ahead, one by two keys or by helpers who reach the threshold up to 10 s. **Switching a device off may too, and so may carrying out a change that has waited, which happens once.** An entry that writes two topics, right after such a change in one of them, waits in the other until its date has come: 10 s at most. The 5 s have to be more than one message and twice what two clocks may differ. They are proposed and not measured.
   - *Why:* whoever may write in a topic could otherwise hold up the very entry that is to stop them, by dating small ones ahead. Nobody can date past somebody with more keys.
   - *Found by a search* over the steps of one topic, in one-way messages: a removal takes 5 to 9 at most, however many entries the other side has left. A payment that three others in the topic hold up at once, with one entry each, takes 17 to 23 instead of 2 to 5. On top come rounds that hostile proposers let run out (item 8).
   - *Reckoned with 100 ms for a message and 3.2 s for such a round:* a payment takes at worst 1.8 s with four members of whom none is hostile, 5.2 s with six and one, 5.5 s with four and one, 11.9 s with seven and two; taking off a stolen phone 0.5, 3.8, 4.1 and 10.5 s. Not measured on devices. A `finish` can put a removal out once, by 2.5 to 3 s for each change that has waited.
   - **In the settled step (item 2) the same order holds, and what is dated too far ahead by one's own clock doesn't count** unless more than half named it. Otherwise one liar who names a change dated a year ahead would have it come first, and everything that waits would be out. Each validator asks its own clock before it accepts a proposal, and again in the next round. *Both halves are needed:* without the exception the model finds two results in one place (`TopicPlaces-halfasks`). With both it holds for four signers, one of them lying, clocks apart by any amount and a change dated a year ahead with a stolen key, and for six in one topic (ac23's run).
   - Built and tested in Chronolog's `topic-histories.ts` (branch `joined`), also with clocks that differ, and in the model (`TopicPlaces-change`, `-clocks`, `-year`).
8. **Whose turn it is to propose moves on by one with every place in a topic.** Otherwise a hostile member who is first in line is first in every place, and costs a round each time: up to eight with seven members of whom two are hostile, instead of three. *How long a voter waits for a proposal is its own matter* and never changes a result: less for one who was silent, and never longer than twice the wait for the middle one of all members, which is three times what a proposal of theirs takes. With four members of whom one is hostile, a payment then takes 1.2 s at worst and not 3.7 (reckoned by ac23).

**An entry is in when it is final in every topic it writes. It is out as soon as one of them has gone past its date without it.** Then it has no effect anywhere, and its author dates it anew. Nothing that is out ever comes back.

**Closings have fixed times,** one every so often by the ledger's setting (`closingEveryMs`), and one right before the validators change. Nobody enters them. After such a time *T* each validator says once: **"closed up to *T*"**, for everything it votes on. From then on it names nothing dated up to *T* any more. *T* stands in the order of every topic like an entry of that date.

- **That one word is its vote in every place where it hasn't named an entry.** Its votes are a chain, so everybody who holds it can tell which places these are, and comes to the same. In each place a validator has one word, the first that its chain gives: the entry it named there, or else the first closing that can come next there. *So nothing is listed by topic,* no tree of histories is signed, and nobody votes again when they learn of an entry later: the word holds for places they haven't heard of.
- *If they don't agree in a topic,* it is about single places, and step 2 settles them. It settles all quiet topics at once: where all votes named say "closed" and nothing else, the closing comes next.
- *A topic is closed up to* T *also by any entry dated after* T *that is final there,* since the dates only rise. So it does no harm if such an entry gets the place and not the closing: the history up to *T* is the same (`one_closing`). An entry dated after *T* and its wait comes only after the closing, so the two rarely meet.
- *When to say it.* Only when the validator's own clock is past *T* by a set wait, so that what is under way gets in. It is no shorter than the longest wait for an entry and one more exchange. From that moment it names nothing new dated up to *T*. It says the word once what it has named by then is decided, in the signers' topics first and then in the others, or a closing would overtake a payment. That is a fixed number of entries, so nobody can put it off by sending more. Meanwhile it says "closed" for a single place where others have named something, or two could wait for each other. A ledger that reckons with liars refuses a wait of 0, and an interval shorter than the wait and one exchange.
- *A quiet time may be skipped.* Whoever closes *T* has closed all times before it too, so validators that skipped different ones still say the same of every place.
- *If the ledger changes the interval,* the old times go on up to the first one at or after the change, and the new interval counts from there.

A closing is final when every topic is closed up to *T*: enough have closed, and so is each topic in which one of them named anything. The state there has one root, which the validators sign with their next vote. Whoever signs two shows that they lie. That there is only one right root is proved (`one_state`).

**Whoever sees a place final hands on the votes that made it so.** A liar may show its own vote to some only, and where it was needed the others would wait for good.

**Nobody leads.** The order is that of the authors' times, in each topic. As the dates rise in every topic, one order fits them all, and entries over several topics can never wait for each other in a circle: what becomes of an entry depends only on earlier ones.

**Why there are never two results.** The first step is that of Bosco (Song and van Renesse, 2008). If an entry is final, at least (*n* + 3*L*) ÷ 2 − *L* honest validators voted for it. So among any *n* − *L* votes it has more than half, and nothing else can be proposed in step 2. No clock is part of that. A network that is split for hours costs time, and never gives two results.

| Needs | |
| :-- | :-- |
| One exchange | *n* > 5 × *L* there, and that few enough honest ones are missing or name something else. All others may lie as they like |
| Step 2 | *n* > 3 × *L* there |
| Never two results | At most *L* lie |

| Validators, *L* | Votes needed | May be missing or lie, for one exchange |
| --: | --: | --: |
| 4, 1 | 4 | 0 |
| 6, 1 | 5 | 1 |
| 20, 2 | 14 | 6 |
| 100, 10 | 66 | 34 |

**How fast**

| | |
|---|---|
| A payment, or anything only one person does with their own things | One exchange. Two entries at one moment happen only if the person sends them from two devices, or cheats |
| Paying in | Nothing to wait for: it is an add, and is final with the payer's side |
| A contract few people use | One exchange, unless two use it at the same moment |
| A contract many use at once | The wait, then one exchange. If the validators still differ, step 2 |
| An entry over several topics | As fast as the slowest of them |
| A closing, and with it a refusal for lack of money or a change of who validates | One exchange after a short wait for what is still under way |

**Hard to censor.** A validator names the earliest entry it holds, and whoever leaves one out can be seen. The liars alone cannot stop an entry that the honest ones hold. In a contested place a lying proposer can put another entry first. Then this one comes in the next place, or is dated anew.

**Whose clock.** Each validator's own, and only for its own votes. A device's clock only dates what it writes. A validator votes for nothing dated further ahead of its own clock than `maxFutureSkewMs`, and nothing dated before the last closing can come in any more. So nobody can bring in something dated long ago.

**Three answers, never two.** An entry is in, out or not decided. A device writes it again only when it is out, and never because time has passed.

**A question in a quiet ledger.** Nobody votes when nothing happens. A device whose payment did not get through would then never learn that it is out. So it may ask, naming the entry of its own that it waits for, and those present answer by voting for the last closing time, once for the whole domain and not for each device. A ledger with one orderer or a committee doesn't need it: there a payment has run out once a batch is dated after its end.

**When a validator lies.** Two results can only come about if more than *L* validators sign histories that contradict each other. Each such pair of signatures is a proof that anybody can check.

- *At once:* a replica that has the proof no longer counts that validator toward any number of votes (built).
- *Then:* the proof is an entry like any other. With it in the log, the validator is no longer enrolled, without anybody voting on it (design). A machine restored from a backup can do this without meaning to. So its owner can enrol again, with a new key, if the voters agree.
- *A deposit* that goes to those who were cheated is an option for validators who do not know one another (not designed). It has to lie where the liars do not decide, such as in another ledger, since so many could also keep the proof out of this one. Against that only the step of section 11 helps.
- **What cannot be proved** is silence, or saying "I did not see it". That can delay an entry or keep it out, and never makes two results.
- A validator that has signed stores first and sends afterwards, and never signs from a copy.

**State.** `topic-histories.ts` in Chronolog (branch `joined`) has step 1 and what follows from it as pure functions. In random runs, with votes in any order and liars who vote ahead, late or for anything, there were never two results. Such runs missed three faults that reading and models found, all three mended since. So nothing was to be wired before a model with several topics passed and Lean had proved the counts. **Both are there:**

- *Proved for any number of members, weights and topics* (`formal/lean/ChronologLedger/Places.lean`): a place has one answer, by votes or settled in step 2 (`one_answer`), of two histories of a topic one is the beginning of the other (`one_history`), nothing is in for one device and out for another (`never_both`), one order fits all topics (`one_order`), all have the same of a topic that is closed up to a time (`one_closing`), and one exchange is enough where all honest ones name the same (`one_exchange`). *Assumed:* at most *L* lie, an honest member has one word on each place, and step 2 settles a place once and only with what the votes shown allow.
- *In a model with two topics* (`formal/tla/TopicPlaces.tla`, by ac23): the same with three honest members and a liar who says anything to anybody at any time, and that a place gets on, that no proposer has a choice, and what a closing waits for. Ten configurations each leave one rule out, and each breaks what that rule is for. A run with three entries over two topics was too large to finish.
- `formal/tla/HeldUp.tla`: how long one voter waits (item 4).

A settlement of many places is as many of the model's steps at once, each with its own votes, so both cover it. *Not modelled:* that a word for all places is one word in each, which is by its definition. *Votes count only among those who vote for the same stretch,* each vote names its start, and an entry dated after a change of the validators gets none before a closing has settled the time before it.

**It runs in sessions** (Chronolog, branch `joined`: `place-voter.ts`, `log-session-places.ts`). What running it settled:

- **A topic that is closed up to *T* is named after *T* alone** (`historyClosed`), whatever was in it. So a new device starts at any closing with nothing but the state there and the votes of the last settlement before, and no digest of histories stands in the state. A vote's word on a place counts only if it is dated after the last closing before that place, or the new device would lack words that others count.
- **Who votes is fixed for a period** (an hour, as the authority named them five minutes before it). So no entry waits for the authority. Each stretch of voters has its own chain of settlements and ends with a closing.
- **Another program or other rules hold from the next period too,** by when every voter has them. Otherwise somebody could date a change before a payment that is in, half of the voters hear of it later, and the payment turns out to be refused. The first program of a topic holds from its own date.
- **An entry counts (`accepted`) when it stands in every topic it writes. Its effect stays (`lasts`) when nothing it rests on is open either.** A page shows "paid" only when it lasts. For a plain payment both come after the same exchange. A call of a contract counts as fast, and lasts from the next closing on, since what comes in there before it can still change what the contract says. *A refusal can still turn into a success* when money comes in that is dated earlier, so it holds up those after it in its topics until the closing. *Open: refusals for good,* such as a false signature, need not hold up anything.
- *Somebody can put off another's `lasts`,* not the payment itself, by small entries to them that stay open for as long as a place can. That ends with the closing, after about a minute.
- *Measured in one process, with real signatures and no network:* four voters awake take a payment in after one exchange, also the first one after three quiet hours. *In a simulation with 100 ms a message:* 0.2 s with eight votes and 28 KB in all. With one of the four asleep the first takes 2.7 s, the next 0.7 to 0.8 s each, 20 votes and 72 KB. Not measured between devices.
- *120 random networks with liars and sleepers, and 100 devices that start in between:* never two results.

**Still open**

- *How many places one settlement can bear.* It matters most if somebody dates many late entries just before a closing, to leave many topics open at once. It has to be measured.
- *Memory and speed* of step 2 with several hundred validators. **It needs no privileged ones:** any set that everybody knows beforehand will do, and it is another one for each group and period. Chronolog's present code takes a committee named in the domain, so it has got a driver for single questions.

## 4. Domains where histories do not fit

A page's domain may take entries that were written offline weeks ago, and a history does not go back. There each closer lists what it has got, and `quietMs` after the last entry it heard of it says that the time is closed through the latest date. While entries keep coming it does so every `intervalMs`. An entry is in with enough listings, and out when so many have closed without it that this can no longer happen (`decideDomain`).

**The gap today.** An entry comes just before its time is closed. Half of the closers see it in time, half do not. Neither group is large enough, votes never change, and the entry stays undecided for good, with everything after it. One dishonest author can do that on purpose, and a slow connection does it by itself. It happened with two of three signers of an authority.

**The way out is step 2 of section 3,** with "in" or "out" as the question, asked about a whole closing at once. The same evidence and the same protocol, so there is one way for both. Rounds of handing on (after Dolev and Strong, `window-rounds.ts`) were built first and are given up: they take 2 × (*L* + 1) rounds always, and where closers were cut off from each other for longer than reckoned, an entry could still stay undecided for good.

**A log that stands still from before stays so:** its votes are cast. It goes on when a missing signer comes back and votes, or by a step (section 11).

That a time closes without those who are away is proved for any weights (`either_ruled_out`). The model of the rounds went with them.

## 5. Presence

**Whoever wants to validate says so once,** with an entry `stands`. It holds the first number of a hash chain with one number for each hour of about a year. A device works its numbers out of its key and keeps nothing. From then on it is *enrolled*, for as long as it was there at least once in the last seven days. Whoever doesn't want to validate writes no such entry, and phones don't by default (`validates`).

**Whoever is there says their next number, and that counts for one period** of an hour. Five minutes before a period begins its voters are fixed. A minute before that comes the *call*: each device that is asked shows its number for this period to those who vote now. The number is 32 bytes, and nobody else can know it. So it proves by itself that the device is there, and needs no signature. A person has one vote, however many devices they have.

**One entry says who is there.** From ten seconds after the call on one of those who vote now writes `present`: one bit for each device asked, and the numbers that make the next seed (section 6). They take turns, five seconds apart, and another one is first in each period. With fewer than 16 enrolled there is one only when somebody comes or goes.

**The voters let in only what is right.** They list the entry only if they heard everybody it says is there, and if nobody is left out whom they heard more than two seconds before its date.

- *One who does nothing isn't there.* Nobody has to accuse them, and no signatures are collected. They write nothing to come back: they answer the next call.
- *An honest one can't be pushed out.* Their number reaches the honest voters in time, and these don't list an entry without them. Liars alone can't let one in.
- *An entry that isn't right gets in nobody's way.* The last one dated in time counts, and one that the voters didn't list falls away.
- *Both margins are needed* (`formal/tla/Presence.tla`). If an entry could be dated right after the call (`-early`), a liar could leave out whom nobody had heard yet. Without the two seconds (`-tight`), one who tells only some of the voters, late, would stop the entry of an honest one.
- *Whoever admits members can't take the ledger over with them at once.* `anchor`, the right to validate, waits like any change of who has a say, wherever the ledger has a waiting time (`noticeMs`). In that time the others can object.
- *Somebody whose key was stolen can be stopped at once,* and nobody gains by stopping others. A stopped validator's votes no longer count, but the number needed stays the same until the period ends.

**Being present is public, so nobody validates under their account.** Whoever reads the log sees each hour which validators are there, and that can't go, since everybody has to count the same ones. Beside an account it would be an "online" sign. Whoever can compare it with the times at which a name pays or writes finds the name within days. So a person validates under a name of its own, used for nothing else (Spec 13 §5). That it is one place for each human is shown by the mark for "one validator's place", and not by the account. *No page shows it beside a person or another name;* a person sees only whether their own validator is there. A ledger without names says so to whoever enrols. (Reasoned. What is left: a validator that goes off whenever its owner's other names fall silent. A small machine that stays on doesn't.)

**Who counts is settled before the period begins,** by those of the period before. It must not be the coming ones who settle it: then two halves of a split network could each settle themselves.

**How many may lie.** The policy says one in how many of those **enrolled**. Liars are always awake, so *L* counts by those enrolled in the last seven days and not by those there now: with 100 enrolled and *L* = 5, all five may still be there when 60 have gone home. **More than 3 × *L* have to be there,** or those of the period before go on.

*It is a share of those who offered to validate, and not of all members* (changed on 2026-12-24). If one in twenty of all members lied and each of them validated, while only one in ten of the honest did, a third of the validators would lie, and no rule could help. Counted by all members the ledger would have stood still from the first day, since phones don't validate by default. So what has to be true is: **of those who offer to validate, no more than one in twenty (or ten) lies.** Many accounts that begin to validate at the same time are the sign to look out for. *Open:* whether only so many may begin in a day.

If too few are present, the last ones who counted go on counting until a next set is settled. If they are gone for good, only the step of section 11 helps.

**A checkpoint says who votes.** The authority's state holds the voters of this period and of the next.

**How a new device learns who signs now,** without going through every period (design, by reasoning). At most *L* of those enrolled lie. So a device that knows the enrolled of some earlier time believes a later root of the authority if 2 × *L* + 1 of them signed it, and that root says who is enrolled and present now. *L* + 1 would do if nobody's key were ever stolen (section 6). Where *L* is 0 it takes more than half of those enrolled, as for readers outside. With 100 enrolled and *L* = 10 that is 21 signatures, or 70 KB. **Such a jump may be at most `noticeMs` long,** since those who left may lose or sell their keys. For longer ones as many signatures are needed as decide. Where validators lock a deposit, the jump has to be shorter than the time for which it stays locked. Whoever leaves deletes the seat key once the last votes they owe are given. It signs votes only, so nothing is lost with it. An invitation or a link names a recent root, so that one jump is enough.

## 6. Groups and the draw

*(Built in Chronolog, branch `light-votes`, 8652b94f5, 24 December 2026: `member-draw.ts`, `member-call.ts`, `group-size.ts`, `log-session-presence.ts`. Tested in sessions with 5 to 7 devices, and with 16 in two groups; not measured with hundreds. The models `Draw` and `Presence` are of the rule before it, when everybody was asked by a signed vote; the reasons they show are the same.)*

**Draw first, then ask only those drawn.** What a period costs then depends on how many liars the ledger reckons with, and hardly on how many members it has.

1. **The seed** of a period is known since the call an hour before. Each person's own hash with it gives a number between 0 and 1. So whoever stays away, comes or goes moves nobody else.
2. **Asked are** the people with the lowest numbers, about 2,048 of them, or everybody while there are no more enrolled. Only they answer the call.
3. **Groups.** The part that was asked is cut into equal pieces, as many as can be while each piece has at least 100 people there, and six times as many as may lie in it. Whoever is in one of these pieces votes together with the others in it. While there are too few for two pieces, everybody there is one group.
4. **The first group decides the authority,** and with it who votes next. The ledger's topics are shared out among the first `groups` pieces, by the hash of their names. A ledger begins with one and takes more when one can't keep up. All others rest this hour.

- **An entry goes to the group of each topic it writes,** above all the payer's, so two payments of the same money always meet.
- **A group only decides in or out.** Every device works out the whole ledger, so no group can make money.
- *How many liars a group reckons with* is worked out from how likely it is that so many fall into it: a group has more less than once in a million years. That is in whole numbers, so every device comes to the same.

| Enrolled | There | One in 20 lies: groups to choose from, size, liars reckoned with | One in 10 lies |
| --: | --: | :-- | :-- |
| 100 | 100 | 1 × 100, 5 | 1 × 100, 10 |
| 300 | 300 | 3 × 100, 15 | 1 × 300, 30 |
| 1,000 | 1,000 | 4 × 250, 38 | 1 × 1,000, 100 |
| 1,000 | 500 | 1 × 500, 50 | 1 × 500, 100 |
| 10,000 | 10,000 | 6 × 341, 56 | 1 × 2,048, 306 |
| 10,000 | 5,000 | 1 × 1,024, 175 | 1 × 1,024, 306 (usually more than one exchange) |
| 50,000 | 50,000 | 5 × 409, 64 | 1 × 2,048, 318 |

*(Calculated with `group-size.ts`. "There" is of all enrolled; of more than 2,048 only so many are asked.)* **So one in ten costs a large ledger far more than one in twenty:** six to ten times as many votes for each payment.

**The next seed.** Sixteen *openers* are drawn from those asked. Their numbers stand in the entry `present`, and the hash of the last seed and of these numbers is the next seed. Nobody has to write an entry of their own for it.

### The two hard cases

**Those drawn who are away.** Of 2,048 asked, half may be asleep at night.

- The groups are made only after the call, from those who are there. So nobody who sleeps is in a group, and a group is never too small to go on.
- The liars all come. That is why the size of a group goes by all who are enrolled and not by those there: the fewer are awake, the larger the groups are and the fewer there are of them.
- Whoever goes home within their hour is missing. A group settles things as long as more than half of it and of the liars reckoned with are there, and does so in one exchange while no more than about a sixth are away.
- If too few are there for one group, those of the hour before go on. *A ledger stops* when more than about 40 % of a group go away within its hour, until enough of them are back. Nothing false comes of it.

**Somebody who tries to steer the seed.** They could choose a number, keep one back, or know a seed early.

- *Choosing a number:* nobody can. Each chain is fixed by its first number, and takes part only after three more seeds were made (`AGED`), which nobody knew when it began. That counts seeds with at least one new number in them, not hours. So a time in which nobody says a number gives nobody anything.
- *Keeping one back:* a liar among the openers may do that, so *n* of them choose between 2^*n* seeds. A person opens with the device that they have enrolled the longest, or more devices would be more choices. The groups are large enough for 2^12 choices each hour. Liars who are asked can also stay away to change how many groups there are, by a few; that is counted in.
- *Knowing one early:* if all openers there lie, they know the next seed an hour before the others. Nobody can do anything with it: they draw people and not keys, a new chain is too young, and nobody can move others. The next openers are again anybody. For a grip on the draw, chance would have to draw nothing but liars four times in a row (`formal/tla/Draw.tla`).
- *What stays:* those drawn are known an hour before they vote, and while they do. In these two hours somebody could attack or bribe them. Shorter periods make that harder and cost more.

- **A home for an account** *(proposal. Not to be built before it is measured how often entries go over two groups. If seldom, it is left out).* An entry over an account and a contract needs the votes of two groups, about 13 KB more with four voters each (calculated). So an account may name a topic as its home, such as the market its owner uses most, and is then decided by that topic's group.
  - *Nobody picks their voters by it.* A home counts from the second period after it was named, and the list of those who joined is final before the seed is made. The group of every topic still follows from the seed and its name. All that is chosen is with whom one goes together.
  - *It is named and not measured.* A rule that goes by who uses a contract most could be steered with entries.
  - *An account moves only at a final closing,* so no place is ever voted on by two groups.
  - *Only so many accounts may join a group,* over all its topics together, and the seed says anew in each period which. The others go by their own names, as without a home. A limit for each topic is not enough: the seed can put several full ones into one group. With 200 for each topic and a liar with 1,000 busy accounts, the worst of 1,000 periods brought 10 times the usual load (calculated, 10,000 accounts in 16 groups).
  - *An account that joined may enter only so many payments between two closings.* Whoever needs more leaves the home.
  - **What it can cost others:** never weaker voters, but a somewhat busier group, up to the two limits multiplied. A ledger refuses limits with which a full group cannot keep its times. What a group can carry has to be measured.
- *Within a period* those drawn are known, and can be bribed or attacked. A shorter one costs more of the hourly votes.

**Nobody has to vote.** A device that would rather not says so (`validates: false` in Chronolog). It doesn't answer the next call, and is no voter from the next period on. An app decides that by battery and connection, and by default it should vote only while its page is open, or on a computer.

### Votes by tag

*(Built for groups of 16 voters and more, in public domains.)* Nearly all of a vote is its signature: 3,648 bytes for a vote on one place, and 335 without it (measured). Inside a group nobody needs the signature while all goes well.

1. **A vote goes to the own group only,** each voter speaking at most about once a second.
2. **In place of the signature it carries a tag of 16 bytes for each recipient,** made with a key that only the two share. Somebody else can pass it on and can't forge it. It is the same entry with the same id, so nothing else changes: the rule of one exchange (section 3) reckons with liars who tell different things to different voters anyway.
3. **One signature stands for all votes before it,** since each names the one before. A voter signs once an hour, at the end of a period, and otherwise only where it has to show something: when a settlement begins, for a root, for what it lists on the authority, when it leaves, and for two seconds when somebody outside the group asks. That signature is over the same entry, so the vote keeps its id. So where anything goes wrong all is as with signed votes, only a little later.
4. *A device stores a vote before it sends it,* as before. Otherwise it could say something else after a crash.
5. **The key of a pair** comes from both sides: each sends the other one box for its wrap key (ML-KEM-768, 1.1 KB), once for good. The wrap keys stand in the authority, so nothing about it is signed. Until both boxes are there, the two use signed votes. *(`pair-keys.ts`, tested.)*
6. **A vote goes round a ring.** No device is linked to all the others, and to hand all 500 tags to everybody would cost more than the signature. So each device passes the vote on to those it is linked to, with the tags only for those whom each is closest to. In a group of 500 with 14 links each, everybody gets it once, after 3.8 hops on average and 7 at most, with some 60 bytes of tags *(Chronolog's `vote-spread.ts`, run with the links that the mesh makes)*. Whoever is behind a device that keeps it back asks for it, and gets it signed.

*Measured in sessions, all in one process* (Chronolog, `bench/many-voters.bench.ts`), what each device sends:

| Voters | Links | One payment | Each of 20 at once | A closing, by tag | A closing, signed (before) |
| --: | --: | --: | --: | --: | --: |
| 24 | 8 | 13.5 kB | 7.5 kB | 12.6 kB | 214 kB |
| 100 | 12 | 41 kB | 17.5 kB | 57 kB | 1,055 kB |

The keys of the pairs are 11 kB for each other voter, once. 200 voters were not measured, nor real devices.

**What waits for a closing** (`closingEveryMs`): that a contract's effect is there for good, that a refusal is, and one root for everything up to it. A plain payment doesn't wait for it. So a ledger of payments can close every ten minutes, and one with busy contracts more often.

- *A tag proves nothing to a third,* since either of the two could have made it. Whoever has to show something shows a signature: to somebody who newly joins, to a reader outside, or of a liar.
- *Somebody outside the group who waits for a payment* says so, and for two seconds all voters sign what they say. That costs the group one signed vote each. Tags for payers and payees outside would be cheaper, since presence says which topics a device has joined *(not built)*.
- *Everybody else hears of a closing from L + 1 of the group's members,* as many as it reckons with there and one more: each gives the same hash over the ids of what came in. *(Built, and tested in random networks with liars. Until sessions use it the vote that closes a time is signed.)*
  - *A member gives it only once all topics of its group are closed for it up to that time.* What came in is then the same for everybody (section 3), so honest members never give two. One who is slower gives it later, and whoever listens only waits. A different one is a lie.
  - *An entry over topics of two groups* stands in the hash of each, if it is in the histories of all topics of that group that it writes. It is in once the groups of all its topics have it, as for the members themselves.
  - *Whoever finds another hash than their own* lacks an entry or has one that isn't in. They ask any member for the list, and the hash shows whether it is the right one.
- *Not keys that are published later,* which would need no pairs: a device whose clock is wrong could be made to believe a payment that is none.

What a member receives in votes, in MB an hour, with everybody there and one payment a second in the whole ledger (calculated from the measured sizes):

| Enrolled, *L* | Groups | Signed, to all | Signed, own group | By tag, own group | By tag, without what the other knows anyway |
| :-- | :-- | --: | --: | --: | --: |
| 1,000, 100 | 2 × 500 | 5,167 | 2,584 | 249 | 71 |
| 1,000, 50 | 6 × 166 | 2,008 | 335 | 32 | 9 |
| 5,000, 500 | 9 × 555 | 6,898 | 766 | 74 | 21 |
| 5,000, 250 | 24 × 208 | 2,675 | 111 | 11 | 3 |

The last column is for votes of about 100 bytes, which leave out what both sides hold: the log, the voter's last vote, the topic and its history. That size is an estimate. On top come the closings (3 to 12 MB an hour with 351 bytes each), the payments themselves (14), the tags on their way to others (some 60 bytes a vote with 500 in a group), and a signed vote an hour from everybody there (4 with 1,000 members, 18 with 5,000).

**Growing further** *(design, not built).* That last number and the lists of who is there grow with all members: some 180 MB an hour with 50,000. Then groups also settle who of their part of the members is there, and topics of the authority go to groups like all others. With a root for each group's topics at every closing a member can keep only the topics of its own group.

**What it costs a member with signed votes,** calculated for 10 payments a member a day. Votes go to the payer, the payee and one relay, and to the whole group only for a closing or a contested place:

| Enrolled, there | *L* | Group | Votes for one payment | A member's own votes, a day |
| --: | --: | --: | --: | --: |
| 20, 20 | 2 | all | 46 KB | 3 MB |
| 100, 80 | 10 | all | 185 KB | 14 MB |
| 1,000, 1,000 | 100 | 500 | 1.3 MB | 68 MB |
| 1,000, 600 | 100 | all | 1.5 MB | 136 MB |
| 1,000, 600 | 50 | 300 | 0.8 MB | 68 MB |
| 10,000, 10,000 | 1,000 | 625 | 1.7 MB | 85 MB |
| 10,000, 6,000 | 500 | 400 | 1.1 MB | 91 MB |

On top come the payments themselves (37 MB a day with 1,000 members, 370 MB with 10,000) and one vote an hour from everybody who is there (82 and 816 MB). Nothing here is measured. **A laptop can take part. Open:** a cheaper form of the presence lists for 10,000.

**What a payee needs to hold.** Enough votes are proof by themselves. For whoever does not have them, *L* + 1 of the group, as many as it reckons with there and one more, say "I have seen this final", so at least one honest validator does. That is a fifth to a quarter as much and takes one more exchange. After the next closing one root covers all payments up to it. Which of these an app waits for is its own choice. Until it has one of them, the payment is *under way*.

**Readers outside** (vaults, other logs, services) keep the last list of signers they were shown. It has everybody enrolled, and every leaving that is announced, with its time. *(Design. Not built. The numbers were calculated day by day by a small program, not by a model of the whole.)*

- *One signature names the finished state's time, the ledger's root and the authority's root together.* So nobody can show new signers without a state to go with them. No honest signer signs two different states for the same time, and a reader only ever goes forward in time.
- **For `noticeMs` after the time of the state the list came with, 2 × *L* + 1 signatures of those on it are enough.** *L* + 1 would be too few: whoever steals *L* + 1 keys just before their holders are taken out could show the reader signers of their own. 2 × *L* + 1 stands twice as many, and there are always enough to sign, since a period needs more than 3 × *L* present and at most *L* of them lie. A reader can ask for more, but may then find too few who sign. The time counts from that state's time and not from when the reader learned of it: otherwise somebody could show it an old list and have it believed for another `noticeMs`. A state dated ahead of the reader's time is refused.
- **Somebody who leaves counts only up to their leaving.** Nobody leaves or is taken out sooner than `noticeMs` after it was announced. So the list names everybody who will leave while that number is enough, and a key sold after that is worth nothing to a reader.
- **After that it takes more than (*n* + *L*) ÷ 2 of the *n* enrolled, and always a wait at home** in which anybody can show another state for the same time. If somebody does, neither counts. The wait is needed also with enough signatures: once half have left, those and the liars together could sign a false list, 60 of the 56 needed with 100 enrolled and *L* = 10. *Where L is 0* it always takes more than half of those enrolled, within `noticeMs` without the wait.
- **So a reader is not left alone that long.** Home keeps one record of each foreign ledger, which all vaults and bridges there read. By default it is renewed well within `noticeMs`. Anybody can do it. Without that a reader gets stuck once about a third have left, or follows a thief if nobody watches during the wait.
- **A new list of signers never changes who may make a step** (section 11). That list changes only by a step of its own. Otherwise a false list of signers would take with it the only thing that can bring the reader back. With it a step does so in every case calculated, but what was paid out until then stays gone.
- *If two histories contradict each other,* whoever the reader has named from the start chooses. Nobody is named by default, and then only a step helps.
- *The reader's time* is its own clock. For a vault it is the time at which the entry that shows the state counts in home's ledger, since every device has to come to the same answer.
- Whoever is enrolled but not present signs a finished state too, when asked, once their own device has worked that state out or has seen the votes that make it final.
- Only a change that is in force makes new signers, never one that is merely announced.

Fixed signers for readers are a setting, and not the default.

### A root of a ledger with many members

*(Design. Not built. The numbers are calculated, and nobody else has looked at the calculation.)* With 1,000 enrolled and *L* = 100, a reader outside needs 201 signatures by the bullets above, some 750 KB, and with 10,000 it needs 2,001. **It is shown a sample, and nobody is drawn beforehand.** This is the idea of [compact certificates](https://eprint.iacr.org/2020/1568) (Micali and others, 2021).

1. *Everybody signs as they do anyway.* Each vote for a closing names the state's time, the ledger's root and the authority's root.
2. *Whoever carries the root out gathers the votes* and makes a tree of them: one place for each of the enrolled, in the order of the list, with the vote or nothing in it, and how many votes stand before it.
3. *The hash of everything draws:* of the list's hash, what was signed, how many signed and the root of that tree. It names some of the votes, and only those are shown, each with its two paths: that this member is on the list, and that this vote is in the tree.

**So there is no group to buy.** Which votes are looked at follows from the finished tree, after everybody has signed. Whoever wants another draw has to make another tree and gets one try for each. A group drawn beforehand would be known for its whole period, and half of 67 people are 34.

**How many are shown.** Let *S* be how many signed, and *P* how many the reader wants to be sure of, here 2 × *L*. If no more than *P* really signed, each draw finds a true vote with a chance of at most *P* ÷ *S*. So 128 ÷ log₂(*S* ÷ *P*) draws leave a forger 2¹²⁸ hashes to try. *Proved* (`lucky_draws`): of the *S*ᵏ ways in which *k* draws can fall at most *P*ᵏ are answered, whatever the tree says of how many stand before whom, **as long as each member has one place in it.** A reader sees that by the place, which has to be the member's own in the list. That the hash draws evenly is assumed. With *L* a tenth of those enrolled:

| Signed, of those enrolled | Votes shown | 1,000 enrolled | 10,000 enrolled |
| --: | --: | --: | --: |
| 90 % | 59 | 251 KB | 265 KB |
| 80 % | 64 | 272 KB | 288 KB |
| 60 % | 81 | 344 KB | 364 KB |
| 50 % | 97 | 412 KB | 436 KB |

On top comes 2 KB for each key the reader hasn't seen. A vote is reckoned at 3.7 KB, and its paths are not shared yet, which would save a part.

**It rests on two rules.**

- *A member signs a closing only once all it covers is final, and never two different ones for the same time.* A sample shows that more than *P* signed. That rules out a second root only because an honest one is among them, and honest ones never sign both. If they could, it would have to show more than half: 181 votes and 770 KB. **The second half follows from the first** (`one_state`): what every topic holds up to a time is the same on all devices that have it closed, so whoever signs only what is final for the device they sign with can't sign two, after a restart or from another device either. No device has to remember which roots it signed. What it has to remember is its votes on places, and it does (section 2). **Owed before it is built:** a test that a device signs no root before the closing is final for it, also after a restart.
- *The list that votes are checked against comes from a root the reader held before,* never from the one that is being shown. Otherwise a forger would bring a list of their own.

**What follows:**

- *What a wrong root takes:* the signatures of more than a fifth of all enrolled, or 2¹²⁸ tries. With 15 % of them it is 2¹⁵², and with 25 % still 2¹⁰⁹ (for 90 % signed). A quantum computer needs about the square root of the tries, one after another. Twice as many votes shown make up for it.
- *Few enrolled:* where 2 × *L* + 1 votes are fewer than the sample, up to about 300 enrolled, they are shown themselves. The reader takes either.
- *The reader holds* the hash of the list of those enrolled, its length and *L*, and no names. They stand in the authority's state, whose root is signed with the ledger's, so each root it takes brings the next list. **For that the list's hash is the root of a tree over the members in the order of their ids,** here and in the step of section 11.
- **Too few signed:** nothing false comes of it, and nobody is drawn anew. Whoever is enrolled can add their vote later, once their device has worked out that state, and the sample gets smaller with each. Until then the reader waits or takes a later root. Below 60 % it is more than an entry can carry today (384 KB), and at 20 % there is none.
- *After more than* `noticeMs` it would take 181 votes with 90 % signed, too many for one entry. So a reader has to be kept up to date, as above.
- *Whoever gathers* loads every vote of that closing, 3 MB with 1,000 members and 33 MB with 10,000. Only for roots that somebody outside needs, and any device or service can do it, since it can forge nothing.

**It isn't the draw of this section, and doesn't become a second one.** That draw needs openers and seeds, because its groups have to be known before they vote. This one is a hash that everybody works out. The groups go on deciding what is final, and the sample only shows outside that enough members signed it.

## 7. When a payment is final

When it is final in the payer's history, and the balance that is final covers this and all their earlier payments (Spec 14 §6). An app shows a payment at once, as *under way*, and as *paid* when it is final. What was written offline for longer is dated anew.

**Money that came a moment ago can still change its place.** As long as something dated earlier may come into the payee's topic, the payee's balance is right and the order in it isn't settled. So somebody can put off the moment from which nothing at all can change there, with small payments to the payee, until the next closing: about a minute. Each costs them one of their own payments, and no money is lost or refused by it.

**An entry that reads something others can change, in a topic it does not write,** waits until that topic is closed up to its date. It has no place there, so one with an earlier date could still change what it read. What never changes, such as a program or an asset's definition, does not count.

**A change of the rules that is waiting** (Spec 12) can be withdrawn until it takes effect. So nothing dated from that moment on is final before the authority is closed up to it. That matters only while a change is waiting whose time comes before the entry's date.

**A change that nobody has seen yet** is the harder case: whoever does not know of it cannot wait for it. So it goes by how far the authority is closed. If that is up to *Fa*, any change still unknown is dated later, and takes effect more than the window and `noticeMs` after *Fa*. **So an entry dated *t* is final only once *t* ≤ *Fa* + window + `noticeMs`.** The `noticeMs` is the one in force at *Fa*, and every known change that would count at or before *t* must count at or before *Fa*. Neither reads a clock or asks who voted, so both hold in groups as well. (Checked by a model of 2.3 million states, without groups or batches; Chronolog, not merged yet.) Two things follow:

- *The authority must be closed again and again, also when nothing happens in it,* at least once in each `noticeMs`, or all payments wait. With 14 days that is a vote now and then. With `noticeMs` 0 every payment waits for the next closing of the authority.
- *It covers only what waits.* So nothing else of the authority reaches an entry in the ledger: not the log's right to write, not its limits for guests, not a ban, not a removed device. The program alone decides who may do what, and nobody can freeze somebody's money through the page.

## 8. Option: an agreed order

`agreed` puts a ledger on Chronolog's lane for agreed batches: members propose batches in turn and vote, with more than two thirds of the weight. A payment is final with its batch, about a second after the members have it. It suits a small committee that is always on. It has no presence and no shards, and stands still when a third is away. This section is about what a batch must contain.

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
- The first batch of the ledger has no certificate before it, and the first one under a new step goes on under other signers. In neither is anything demanded. A single orderer has no lists.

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

Then those present cannot settle who comes next. **The people can, by a step of the log** (spec 09 §4): more than two thirds of the accounts sign it, settled in rounds, and it is in force at once. In a ledger run by its members these are the voters. They sign with their accounts and not with keys kept apart for it, so whoever has replaced a lost phone can still sign.

**It is the same step, and nothing in it is new** (proposed 2026-12-23, reasoned only; Chronolog's plan leaves it out so far):

| Question | One orderer or a committee | Members, in the order of the dates |
| --- | --- | --- |
| Who decides from then on | The step, with the domain's new finality: keys and weights | The step, with the domain's new finality: the root and the length of a list of *who is enrolled*, in the order of their ids, each with the key that signs votes. It is a tree, so one member can be shown without the rest |
| From where | The `prev` of the new orderer's first batch | *The first closing under the step names the closing it goes on from.* Those named in the step settle it as one place, before they vote on anything else |
| Which one is later | The number and hash of the step in every header | The same in every vote |
| Until when | – | Those named count as present until the first period after it, whose list they settle |

- **Once a device holds a step, no vote made under an earlier one counts** for anything that isn't in the chain the first closing goes on from. Two votes for one place under different steps don't contradict each other. Under the same step they still prove a lie.
- *The list itself travels apart.* There may be thousands in it, and whoever only follows the steps doesn't need the former ones. Whoever signs the step has to have seen it. A device that lacks the present one can't count votes yet, and asks for it.
- *What the new ones owe,* and nobody can check: they ask everybody for the newest closing and for what became final after it, and vote for that first, in its old order.
- *Going back:* a device follows by itself, over nothing it has held for longer than the waiting time, as in every other ledger (spec 09 §4).
- *A step isn't needed for everyday changes.* Who enrols, leaves or is put out is an ordinary entry, as long as enough are there to settle it. The step is for the day on which they aren't.
- **A gap, open:** somebody named in both lists tells no lie by voting under each step, and something final under the old one can be missing from the first closing, if those present never saw enough votes for it. ade5 is looking for the rule that closes it.
- **It needs a model before anything is wired,** and ade5 is writing it: two steps after the same list, half of the network hearing late, and votes of the former ones that arrive after the first closing.

If a third of the seats have died, all the people are still there. If a third of the *people* refuse, there is no quorum above two thirds either. The rest can go on as a ledger of their own from a head they agree on, and each vault and page chooses which one it follows.

## 12. Order of work

| | What | Where | Needs |
| :-- | :-- | :-- | :-- |
| 0 | Votes as ordinary entries (section 2), in place of `AnchorStatement` | Chronolog | The signed format of 0.4.0 |
| 1 | One exchange for each place, and one chain of settlements behind it for all that is open, also for the windows of section 4 | Chronolog's program for validators | The model with several topics, and the counts in Lean |
| 2 | Who is there, hour by hour (section 5). *Built* | Chronolog's authority | 1 |
| 3 | One vote an account, seat keys | Chronolog's authority, ledger profile | 2 |
| 4 | A preset `members` in the ledger. *Built.* The page: how many are present and whether that is enough, what is under way, what was left out | Ledger | 2 |
| 5 | Final by account | Ledger and Chronolog's fold | Spec 14 |
| 6 | Groups and the draw (section 6). *Built* | Chronolog's program for validators | 1, 2, Spec 14 |
| 7 | For the option: lists in votes, sealed entries | Chronolog | Spec 09's header |

**Tests that must exist for 1, 2 and 6:** liars who vote ahead, late, or for what was passed; entries over several topics; a network split for hours; a clock that is wrong; a validator that restarts in the middle of a decision; a proposer who lies; a liar whose entry leaves an honest one out, and a period at whose end too few are left (both there); a liar who tells only some that it is there; openers who keep their number back; a person with many keys. *There so far:* random networks with liars, cut lines and wrong clocks, all together and in two groups drawn anew halfway; twelve sessions through seven draws, with one who falls asleep, an opener who keeps its number back, and eleven who decide together again; openers who all lied, and the draws after them; a person with two devices and three keys that work for them. *Missing:* the liar who tells only some that it is there, in sessions.

**Still to be proved in Lean:** the period's list and the groups are the same for everybody, and how seldom a group has too many liars. The rest of the counts is in `Places.lean` (section 3).
