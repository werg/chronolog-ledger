# How a ledger that is in use changes its program

Status: design for review, 23 December 2026. **Built:** a replica runs whatever program its log binds (§2, rule 1), the state goes over as it is (rule 2; `LedgerSession.change`, Spec 00 §3.2) or through the new program's `adopt` (§5, in Chronolog), and changes wait where voters govern (§4). A transaction can name the only rules it is good under (§6). A vault goes on through a change of the rules, since it knows only the money book (§8). Not built: the proofs of §5.

It rests on [11-BATCH-PROGRAMS.md](11-BATCH-PROGRAMS.md): the ledger's rules are a WebAssembly module, which is content of the log, with the money book and the contracts as modules below it, and its state is a root. Each layer changes by itself: the rules by a rebind of the log's authority, the book by an announcement of the rules, and a contract by one too, if the rules give anybody that right ([04 §6](04-PROGRAMS.md)). This page is about the rules, unless it says otherwise.

## 1. The problem

A ledger's binding names the hash of its program. When this was written a replica refused every ledger that named another program than the one its own code brought, so the first new version of the rules would have made every existing ledger unreadable for whoever had it. That is no way to keep somebody's money. Today a replica runs any program that answers by the ledger's interfaces, and says `LEDGER_INTERFACE_UNKNOWN` of any other (`LedgerSession.refusal`). What is still missing is what holders can rely on when the rules change.

## 2. The rule

1. **Each stretch of the log runs with the program bound for it.** The replica takes the module from the log. It brings no rules of its own, so there is one way to run a ledger, not one for each version. A native build of the same rules may stand in for the module where it is faster, if it gives the same bytes; the module in the log is what counts.
2. **The state goes over as it is.** A new program starts from the root the one before it left. Nothing is issued again, and no transaction runs twice.
3. **What is final stays.** A transaction keeps the outcome it had under the program it was ordered under.
4. **Nobody changes the rules overnight.** A change is announced in the log and takes effect after a waiting time, which the ledger's genesis sets (§4).

## 3. Who may change it

The log's authority, as for everything else: the owner, more than two thirds of the governors (`packages/runtime/src/voters.ts`; `bind` is among what only they may do together), or whatever replaceable governance program is bound on the log's authority (built in Chronolog 0.4.0, `authority-decides.ts`: proposals pass under that program and it can itself be replaced under its own terms). **Governors are everybody in the group that governs, and more than two thirds of all of them must agree,** not of those who happen to be present. Being present decides who validates payments ([10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md) §5), and never who changes the rules. Otherwise a few could do it at night. The two groups can have the same members. There is no list of approved programs, signed by somebody or shipped with a release: whoever kept it would stand above every ledger (§7).

**What a holder has to know.** *Whoever can change the program can change what your money is worth.* Two thirds of the voters can bind rules that give everything to one of them, and an owner alone can do so in a ledger without voters. No mechanism in the rules prevents that, because it is the rules that change. What protects a holder is:

- who the voters are, which everybody in the log can see;
- the waiting time, in which a holder can leave;
- `seal`: the authority can give up the right to change the program for good. Then nobody can mend a fault in it either.

An interface says which of these a ledger has: who can change the rules, how long before, or that nobody can.

## 4. The waiting time

- **It is the wait of a rule of the log** (`waitMs`, Chronolog's `docs/AUTHORITY_MODEL.md` §2.9): the one that asks the voters about `bind`, `govern` and `seal`. `LedgerSession.bind` sets it (`noticeMs`) when the ledger is made: 14 days unless something else is said there. 0 is right for points among friends. Where an owner decides alone there is none, since it would be worth no more than the owner's word (below).
- **A change waits from the moment it is decided:** when enough voters have agreed, by the time of the log's authority. The date its author wrote on it counts for nothing. It is due `noticeMs` later, by the notice in force when it was decided. Until then the program before it runs, and everybody sees the change: which program, which config, from when (`LedgerSession.rulesStand`).
- **Then anybody who belongs to the log carries it out** (`carryOut`). The members' devices do that by themselves when it is due (`runMember`), and try again an hour later if they couldn't.
- **The waiting time covers itself.** A change that shortens `noticeMs` waits for the old `noticeMs`. So does giving somebody `bind`, or two thirds could first make themselves one and then change the program at once.
- **It covers the *rule* by which the ledger is ordered, too.** What waits is a change of the rule by which someone orders or validates. What a rule already in force does by itself, such as a member taking a seat or no longer being present, does not wait. **A new way of ordering** that did not exist when the ledger was made is a change of the rules like any other: decided by the same people, after the same waiting time. The names of those ways a domain may use are not sealed for good, or no ledger could ever move to a better one. **The one quicker way is the step** ([09-LEAST-WORK.md](09-LEAST-WORK.md) §4): any two of an owner's three keys, or more than two thirds of several parties, name another orderer at once. It changes the signers and nothing else: the program, `noticeMs` and the time from which a waiting change of the rules counts stay as they are. **Where the owner alone decides, the waiting time is worth no more than the owner's word,** since they can put in an orderer of their own that dates its batches as it likes. An interface says so.
- **A waiting change is an ordinary proposal** of the log's authority that has passed. There is no list of its own for it. Which acts wait is settled for every relation of the authority by one table, in Chronolog's `docs/AUTHORITY_MODEL.md`, by what somebody could do afterwards.
- **Several changes can wait at once,** each with its own day. Until it is carried out each voter can take back their yes (`withdraw`). If too few are left it is decided no longer, and if others make up for them it waits anew. If what a change is about is different by the time it is due, because another came first, it is judged anew by the rules in force then, and waits again.
- **The switch lies where the change is carried out,** in the order of the log. What is final before it ran with the old program, and what comes after it runs with the new one.
- *Modelled* (`formal/tla/RulesWait.tla`): whoever looks once in each notice has seen every change wait before it holds, whatever is withdrawn, shortened or decided anew in between. Where a shorter notice covers itself, that fails.
- **A client shows a waiting change to everybody who holds something**, without being asked. The proved apps have it on every screen, over everything else, for as long as it waits (`Finality.LoudChange`, proved for each of them).
- **Nothing is exempt from waiting**, because nothing in the config has to be quick. The log's authority cannot take anybody's key out of use in the ledger. Whose keys may act for a person lives in their `account` contract ([Spec 04 §7](04-PROGRAMS.md), [Spec 13 §1](13-people.md)): its id is the hash of what it begins with, and only its members and chosen helpers change its rules. A right to spend is ended at once by its members. So a stolen phone is its owner's to stop, and nobody else's money can be stopped with it.

**Whose time that is.** The log's, not a person's. How far it can be trusted depends on who orders:

| Who orders | What bounds the time of a batch |
|---|---|
| Members, more than a third of them honest | Time only goes up, and an honest member votes for no batch dated further ahead than `maxLeadMs`. While entries keep coming it stays near real time |
| Two thirds who lie together, or a single orderer | Nothing they could not get round. They can date a batch right after the last one, which in a quiet ledger may be weeks ago, or prepare batches and show them late. Then a change is in force when the others first see it |
| Nobody: the order of the authors' times, with windows that close ([10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md)) | The window. An entry can be dated back no further than the longest time an entry may take to be let in, so the waiting time is counted from the change's own date plus that time. While it is undecided whether the change is in, nothing after it is final |
| Nobody, and nothing closes | Nothing. An author can write any earlier date |

Against the second row no rule in the log helps. A device can at least notice it: it remembers by its own clock when it first saw a change, and tells its person if other rules hold sooner than was promised (`NoticeWatch`, on the same banner). It also says whether it was open all that time. If it wasn't, nobody else need be at fault.

**There is no quicker way for faults in the rules.** If one is found, its repair waits too, and the announcement shows the fault to everybody. A way round the waiting time would be the way everybody has to fear. A ledger that would rather have repairs quickly sets a short time and says so.

**Leaving** means paying out or passing on what one holds, under the old rules. The same two thirds can prevent it by leaving a member's transactions out, and the waiting time alone does not help against that. [10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md) §3 does as long as no more than *L* lie, and it is not built. Until then the waiting time warns people. It does not protect them from two thirds who act together against them, and an interface must not say that it does.

## 5. Taking over the state

Every module says what it is in one answer that needs no state, `about` ([11-BATCH-PROGRAMS.md](11-BATCH-PROGRAMS.md)): its interfaces, its tables of amounts, and `adopts`. The last lists the earlier modules, by hash, whose state it can take over, and for each of them one of

| Answer | Meaning |
|---|---|
| `same` | It reads the tables as they are. The root before is the root it starts from |
| `converts` | The layout of the tables changes. It brings the one step that converts them |

A module that is not in the list is not taken over. So no release can leave the question open: a program that says nothing about the one before it cannot follow it.

**The conversion** is a message of its own, `adopt`, with the root before, the config and the key. It asks for rows by the same words as `run` and writes by them too.

- **It goes topic by topic, and never moves a row to another topic.** The names of topics and the place of each row belong to the format and not to a release. **What becomes of a topic depends on that topic, its name and the two configs alone.** So it can be shown alone, and a device can do it beforehand while the change waits, and again only for topics that have changed since. Otherwise the switch would stop a ledger with a million accounts.
- **What it may cost grows with the size of the topic,** and all are converted or none. With a fixed limit somebody could fill their own account until its conversion went past it, and so block every change, repairs included.
- It counts from the moment of the switch, before any transaction there, and is a step of its own in the ledger's history: its input is the two module hashes and the config. A judge can be shown it like any other step, and the batch signs the roots before and after it.
- It reads and writes whole topics. So it is not bounded by the size of a step ([07-DISPUTES.md](07-DISPUTES.md) §7.2). So the tables of a money book that vaults go by are never converted ([07 §8.4](07-DISPUTES.md)). A layout is still changed only when nothing else will do. A new table beside the others needs no conversion.
- **It must keep the whole ledger.** Read from the tables after it, the ledger is the one read from the tables before it, in every kind of row ([15-ONE-WAY-FOR-EACH-THING.md](15-ONE-WAY-FOR-EACH-THING.md) §5). Sums of money are not enough. If the marks of `once` were lost, an old transaction could happen again; without the marks of the messages taken, an exit from another ledger would be paid twice. What a release changes on purpose it names, and proves by itself.

**What each release proves about each program it `adopts`,** for `same` and `converts` alike:

1. *It starts from what it relies on.* Every state the old rules can reach meets what the new rules' theorems assume (`Good` and the other invariants). `same` needs this too: new rules might rely on something that the old ones never ensured.
2. *The conversion keeps the ledger*, as above.
3. *Contracts mean the same.* What an existing contract allows and forbids is the same under the new rules. Without that, a contract that "never changes" is worth only as much as those who decide about the rules.
4. *How many steps the conversion of a topic takes at most* for so many rows. A replica has a fixed ceiling, the same everywhere.
5. *The conversion cannot fail* on any state that the old rules can reach. Otherwise a member could bring the state into a form on which it fails, and so block every change, repairs included.

Lean proves these of its own version of the rules and of the conversion. That the module does the same rests on comparison runs, as for the kernel. Programs that a group wrote itself come with no such proof, and a client can only say so (§7).

**The same module with another config takes over as it is.** Chronolog doesn't ask the program about it, so no setting may change what a row means. Every setting there is only says what later entries may do.

**If taking over fails,** because the module does not know the one before it, or because the conversion fails, the change does not take effect: the program before it goes on running, and Chronolog keeps the reason beside the binding (`BATCH_PROGRAM_NOT_FOLLOWED` for whoever proposes it). All replicas come to that alike, since it follows from the log alone. Only a refusal by the module, a fault in it or its own limit counts as that. If a device lacks memory or content, that is its own trouble, and it tries again. Whoever proposes or endorses a change is told beforehand, because their own replica tries it on the present state (`trial`).

## 6. What a transaction was signed for

A person signs after seeing what a transaction does. Under other rules the same bytes may do something else. **By default it stays good after a change all the same:** an accepted change should not undo what somebody signed only because they were not looking. Whoever wants it otherwise says so in what they sign. *Built:* `rules` in what the rules are told (`Own`, [Spec 03 §2.1](03-RESOURCES-AND-AUTHORITY.md)) is null, or the hash of the only rules that it is good under.

- *The hash* is `SHA-256("chronolog-ledger/rules/v1" || CBOR({ logId, domainId, module, config }))`. So another module changes it, and so does any setting, the book and its config among them, since the rules' config names both. The program computes it from what its host says of the place, and a page gets it from `rules()`.
- *Null:* the rules in force when it takes effect decide, whichever they are. Its own limits hold as before: what is taken from whom and who gets it stand in its body, and so does until when it is good. What new rules make of those bytes is up to them. That is the price of the default, and the waiting time (§4) is there so that people can look first. What moves and to whom they can't change at all: that is the book's, and they can only say no (Spec 07 §8.2).
- *Named:* it is accepted under exactly these rules (`only_these_rules`), and refused under all others with `intent:other_rules`, for good and without effect. An approval window says so in words. If the same rules come back later, it is good again as long as its time lasts, so what is to end names a time as well.
- *The state keeps no list of earlier rules.* Nothing asks for it: an intent names the rules it is good under, and not those that somebody happened to see.
- *If it was refused for the change,* the device draws it up again and asks its person again.
- *Beforehand,* a device says what a change that waits makes of transactions that are still open (`LedgerSession.foretell`). It tries each on two copies of the state it has, one under the rules of now and one as if the change had just been carried out (Chronolog's `openCandidate` with `after`), both at the first moment at which the new rules can hold. It compares the answer, the balances of every account the transaction uses, and the rows and the state that it names:
  - *the same;* *refused then,* with what the new rules say; *something else,* where somebody would end up with other amounts; or *over before that,* by its own `validUntilMs`;
  - *can't be tried,* where it can't be carried out now either, such as while somebody has yet to agree. A trial says nothing then, and the device doesn't guess.

  One that names its rules is decided by their hash alone. What an entry would cost is left out of both and is said by `cost`. If the new program can't take the ledger over, the one of now goes on, so nothing changes. It is what this device knows now and no promise, since the state goes on until then. A page tells it with the news of the change, for the payments that wait in a shared account for others to agree (`changeMessage`). Their last member's device finds out. The others learn no more than that it can't be tried yet.

**Nobody pays twice by signing again.** If the first was accepted under the old rules after all, a second one would go through as well. So every transaction has a `once` ([14-TOPICS.md](14-TOPICS.md) §3), and the one drawn up again keeps it. Then its mark refuses the second, also across a change of program, since the marks go over with everything else (§5).

Things signed to last, such as an agreement or an offer, rest on contracts. **A new version never changes what a contract that is already there decides.** A contract is a WebAssembly program, named by the hash of its bytes, and Chronolog's host runs it and counts what it takes. The ledger's version has no part in that. What another *book* could change is the question a contract is asked and the price of an ask. A contract asked for under an old price still gets the fuel its asker named.

## 7. Any program, and what a client says about it

**A ledger belongs to its log.** The rules are in the log, and Chronolog runs them. So every program that a log's own authority has bound runs, whoever wrote it. No release of ours has to know it, no server has to allow it, and a group may have rules of its own.

**It cannot harm the device that runs it.** That is what makes this safe to say, and it rests on the limits of [11-BATCH-PROGRAMS.md](11-BATCH-PROGRAMS.md) alone, never on who wrote the module: all it can import are words about the state of its own topics, so it has no clock, network, files or keys of the device; its work is metered (§5 there) and its memory bounded; and it sees nothing but the state of its own topics and the facts sent to it. In a private ledger it never sees a key. Bad rules can ruin the ledger they are the rules of, and nothing else.

**A client reads and writes through named interfaces.** A program says which it offers, by name and version, such as `ledger/book/1` for balances, rows and definitions, `ledger/rules/1` for freezes, and `ledger/transaction/1` for the form of what is signed. The client asks the program (`query`) and never goes into its tables. So it works with every program that offers an interface it speaks, and a new layout or new rules do not touch it. If the program offers none, the client goes on folding, so roots and finality stay right, and says by name what is missing (`LEDGER_INTERFACE_UNKNOWN`, with the names). It refuses nothing for good.

**What a person sees before signing comes from the program itself.** The client runs the transaction on the present state (`trial`) and shows what changes for that person, by comparing the roots before and after (`changes`). That is true under any rules. The words a client has for the kit's own contracts come on top.

**The hashes a package ships are a label.** Its file `programs.json` has a line for each release: the module's hash, the version, what it `adopts`, and its interfaces. By it a client can say "ledger 1.3" or "rules of its own". It never decides whether a ledger runs, can be read, or can be paid from.

- Whoever takes value from outside goes along with an accepted change by default, and a waiting one (§4) tells them in time. Whoever wants to look at each version first names module hashes themselves. They then stop at a change until they have named the new one.
- A client says when the rules are not of a known release, since nobody here has looked at those. That is a remark and no warning sign: a group that wrote its own rules did nothing wrong.

**What a new client checks at the first binding.** Today every replica builds the genesis state again, so that nobody can start a ledger with value nobody issued. The module does that itself: the binding names a genesis and never a state, and `start` makes the first root from it. A rebind names neither. With rules of its own a ledger can of course issue what those rules allow, and that is what the label is for.

## 8. Vaults

A checked vault at home knows the away ledger by its money book ([07-DISPUTES.md](07-DISPUTES.md) §3.1): by the book's module and config, and by nothing of the rules above it.

- **Judging an old step.** Home has to run the book that the away ledger had at that step. The vault names its hash, so the module has to be content of home's log for as long as the vault is open, and whoever opens the vault puts it there. A home that changes its own programs loses nothing: the vaults it has go on with the modules they name.
- **What such a judgment costs, and where it ends.**
  - *One measure for everybody.* Home runs the shown step alone, in a fresh instance, and the runner takes what the module may use at most out of the fuel of the ask that brings it. So a step that ended there ends here, with the same outcome.
  - *Past that there is no answer.* The same if the instance runs out of memory or answers nonsense: **it convicts nobody**, and is no refusal of the transaction either ([07-DISPUTES.md](07-DISPUTES.md) §3). Nor is it a fault of the device, or a bad module could stop home.
  - *The entry declares the module* as its `content`, or there is no verdict ([Spec 07 §7](07-DISPUTES.md)).
  - *No judge inside a judge.* A judged module may not ask for another. A checkable ledger holds no checked vaults anyway.
  - *The runner keeps the verdict* by the module and the question, so whoever asks again hears the same.
  - In Lean the judge is a parameter already. The theorems about vaults then say "by the rules of the module the vault names", whatever they are. That these are a money book is proved only of our own modules.
- **When the away ledger changes its rules, its vaults don't notice** ([07 §8.4](07-DISPUTES.md)): they go by the book and the contracts, and the rules above them can say no but move nothing.
- **When it changes its book, they close,** by the last state that stood under the old one. `LedgerSession.propose` refuses such a change, unless the caller says it knows (`VAULT_WOULD_CLOSE`).
- **What can be claimed under the old book** stays claimable before the change and after it, for as long as the vault is open: every step up to the last root under the old program, judged by the module the vault named for it.

## 9. What this needs of Chronolog

Built there: the notice of a quorum and what waits for it, `adopts` in the answer `about`, the message `adopt`, and what a topic does when taking over fails. Missing are:

1. a judge that runs a module other than the one that asks for conversions: today it judges steps (`Step`, `Refused`), and no piece of an `adopt`;
2. keeping the modules of all earlier stretches as content for as long as anybody replays them, and those of open vaults.

None of it is about money, so other programs on a log can use all of it.

## 10. Before it ships

- A ledger is made with version A, used, changed to B with a conversion and then to C without, by voters. A replica that was offline all the time, one that starts from a checkpoint, and one that replays from the genesis come to the same roots.
- The same with a change that is replaced while it waits, one that is withdrawn, one that cannot take over, and a shortened waiting time.
- A payment that names no rules is carried out under B, and whoever enters it pays no more than they signed for. One that names A, and one that names B but is placed under A, are refused by name.
- A client that never heard of B's hash reads balances and pays under B, since B offers the same interfaces, and labels it as rules of its own. With a program that offers none of them it folds on and names what is missing.
- A module that loops, asks for memory without end, answers nonsense or gives another root on a second run stops nothing but its own ledger, and tells nobody a key.
- An exit begun under A before the change is paid after it.
- A payment accepted under A at the last moment, and drawn up again for B with the same `once`, is paid once.
- New rules that read an old payment as going to somebody else, or as a larger one, do not get it carried out that way. The money book holds them to it, inside the ledger as for vaults (Spec 07 §8): what a signature moves is read there, and the rules that change have no say in it.
- In Lean: the waiting time (§4), the three statements of each release (§5), the same question for every contract (§6), and what a vault can still be shown (§8).
- In TLA+: all replicas switch at the same place, also when the change and the transactions reach them in different orders.

## 11. Settled in review, and open

- The default is 14 days where there are voters, and 0 where one owner decides alone, since that owner is trusted with everything anyway. An interface always shows it.
- `sources` wait. They decide whose word counts, which is as good as a rule. `roles` go: nobody who runs the log decides who may act in the ledger.
- What was signed stays good after a change, of the config as of the program (§6). Refusing it was simpler, and would have made everybody sign again what was under way.
- The ledger's rules can bear a judge that runs another module (§8), by that module's own measure and under a ceiling of home's.
