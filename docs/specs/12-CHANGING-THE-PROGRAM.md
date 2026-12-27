# How a ledger that is in use changes its program

Status: design for review, 23 December 2026. **Built:** a replica runs whatever program its log binds (§2, rule 1), and the state goes over as it is (rule 2; `LedgerSession.change`, Spec 00 §3.2). The rest is not. It belongs in the first release that pages keep real ledgers with.

It rests on [11-BATCH-PROGRAMS.md](11-BATCH-PROGRAMS.md): the ledger's rules are a WebAssembly module, which is content of the log, and its state is a root.

> **Will change with [Spec 13](13-people.md)** (persons and their devices, a transaction's new form, its price, freezing by asset): its §16 lists what in this page. That is written in here when persons are built.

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

- The domain's record names `noticeMs`. It is set where the domain is made. It may be 0, which is right for points among friends, and then an interface says that the rules can change at once.
- An accepted change has an **effective time**: the time of the batch that completed it, plus the `noticeMs` in force at that place. The date its author wrote on it counts for nothing. Until then the program before it runs, and the waiting change is part of what everybody sees of the ledger: which program, which config, from when.
- **The waiting time covers itself.** A change that shortens `noticeMs` waits for the old `noticeMs`. So does a change of the voters' number or of who has `bind`, or two thirds could first make themselves one and then change the program at once.
- **It covers the *rule* by which the ledger is ordered, too.** What waits is a change of the rule by which someone orders or validates. What a rule already in force does by itself, such as a member taking a seat or no longer being present, does not wait. **A new way of ordering** that did not exist when the ledger was made is a change of the rules like any other: decided by the same people, after the same waiting time. The names of those ways a domain may use are not sealed for good, or no ledger could ever move to a better one. **The one quicker way is the step** ([09-LEAST-WORK.md](09-LEAST-WORK.md) §4): any two of an owner's three keys, or more than two thirds of several parties, name another orderer at once. It changes the signers and nothing else: the program, `noticeMs` and the time from which a waiting change of the rules counts stay as they are. **Where the owner alone decides, the waiting time is worth no more than the owner's word,** since they can put in an orderer of their own that dates its batches as it likes. An interface says so.
- **A waiting change is an ordinary proposal** of the log's authority that is complete and has a time. There is no list of its own for it. Which acts wait is settled for every relation of the authority by one table, in Chronolog's `docs/AUTHORITY_MODEL.md`, by what somebody could do afterwards. An endorsement can be taken back until the change takes effect, and the voices are counted again then.
- One change waits at a time. Another accepted change replaces it, and its waiting time starts anew. It can be withdrawn by whoever could have made it.
- **In the order of the authors' times the switch lies at the effective time itself.** Whatever is dated before it runs with the old program, also if it arrives later, and whatever is dated from then on with the new one. A withdrawal counts if it is dated before it. So nothing dated from then on is final before the log's authority is closed up to that moment. For a change that somebody has not seen yet, the rule in [10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md) §7 holds: an entry is final only if its date is at most the window and `noticeMs` after the point up to which the authority is closed.
- **In an agreed order** the first batch whose time is at or after the effective time is the first to run with the new program. **The switch comes before everything else in that batch.** So a change or a withdrawal that stands in the same batch comes too late for the old change, and is judged as one to the new program, with a waiting time of its own.
- *To be proved:* between the batch that completes a change and the first that runs it lie at least the `noticeMs` in force at its completion, whatever is replaced, withdrawn or shortened in between.
- **A client shows a waiting change to everybody who holds something**, without being asked, and again shortly before it takes effect.
- **Nothing is exempt from waiting**, because nothing in the config has to be quick. The log's authority cannot take anybody's key out of use in the ledger. Whose keys may act for a person is a table of the ledger's own (`people`): a person's id is the hash of their first key, and only that person's devices and chosen helpers change the list. A device that may only pay is removed at once by one that may change devices. So a stolen phone is its owner's to stop, and nobody else's money can be stopped with it.

**Whose time that is.** The log's, not a person's. How far it can be trusted depends on who orders:

| Who orders | What bounds the time of a batch |
|---|---|
| Members, more than a third of them honest | Time only goes up, and an honest member votes for no batch dated further ahead than `maxLeadMs`. While entries keep coming it stays near real time |
| Two thirds who lie together, or a single orderer | Nothing they could not get round. They can date a batch right after the last one, which in a quiet ledger may be weeks ago, or prepare batches and show them late. Then a change is in force when the others first see it |
| Nobody: the order of the authors' times, with windows that close ([10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md)) | The window. An entry can be dated back no further than the longest time an entry may take to be let in, so the waiting time is counted from the change's own date plus that time. While it is undecided whether the change is in, nothing after it is final |
| Nobody, and nothing closes | Nothing. An author can write any earlier date. A ledger with `noticeMs` above 0 is refused there |

Against the second row no rule in the log helps. A device can at least notice it: it remembers by its own clock when it first saw a change, and tells its owner if the change took effect sooner than announced.

**There is no quicker way for faults in the rules.** If one is found, its repair waits too, and the announcement shows the fault to everybody. A way round the waiting time would be the way everybody has to fear. A ledger that would rather have repairs quickly sets a short time and says so.

**Leaving** means paying out or passing on what one holds, under the old rules. The same two thirds can prevent it by leaving a member's transactions out, and the waiting time alone does not help against that. [10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md) §3 does as long as no more than *L* lie, and it is not built. Until then the waiting time warns people. It does not protect them from two thirds who act together against them, and an interface must not say that it does.

## 5. Taking over the state

Every module says what it is in one answer that needs no state, `about` ([11-BATCH-PROGRAMS.md](11-BATCH-PROGRAMS.md)): its interfaces, its `guard`, and `adopts`. The last lists the earlier modules, by hash, whose state it can take over, and for each of them one of

| Answer | Meaning |
|---|---|
| `same` | It reads the tables as they are. The root before is the root it starts from |
| `converts` | The layout of the tables changes. It brings the one step that converts them |

A module that is not in the list is not taken over. So no release can leave the question open: a program that says nothing about the one before it cannot follow it.

**The conversion** is a message of its own, `adopt`, with the root before, the config and the key. It asks for nodes as `run` does and answers with the root after.

- **It goes topic by topic, and never moves a row to another topic.** The names of topics and the place of each row belong to the format and not to a release. **What becomes of a topic depends on that topic, its name and the two configs alone.** So it can be shown alone, and a device can do it beforehand while the change waits, and again only for topics that have changed since. Otherwise the switch would stop a ledger with a million accounts.
- **What it may cost grows with the size of the topic,** and all are converted or none. With a fixed limit somebody could fill their own account until its conversion went past it, and so block every change, repairs included.
- It counts from the moment of the switch, before any transaction there, and is a step of its own in the ledger's history: its input is the two module hashes and the config. A judge can be shown it like any other step, and the batch signs the roots before and after it.
- It reads and writes whole topics. So it is not bounded by the size of a step ([07-DISPUTES.md](07-DISPUTES.md) §7.2). On a ledger that vaults check, a large topic is therefore converted in pieces, each a leaf in the tree of steps: in go the topic, the old module and config, and the place to go on from, and out comes the root. The first claim under the new rules begins with them, and they need no signature of their own. A layout is still changed only when nothing else will do. A new table beside the others needs no conversion.
- **It must keep the whole ledger.** Read from the tables after it, the ledger is the one read from the tables before it, in every kind of row ([15-ONE-WAY-FOR-EACH-THING.md](15-ONE-WAY-FOR-EACH-THING.md) §5). Sums of money are not enough. If the devices' running numbers or the marks of `once` were lost, an old transaction could happen again; without the bits of the messages taken, an exit from another ledger would be paid twice. What a release changes on purpose it names, and proves by itself.

**What each release proves about each program it `adopts`,** for `same` and `converts` alike:

1. *It starts from what it relies on.* Every state the old rules can reach meets what the new rules' theorems assume (`Good` and the other invariants). `same` needs this too: new rules might rely on something that the old ones never ensured.
2. *The conversion keeps the ledger*, as above.
3. *Contracts mean the same.* What an existing contract allows and forbids is the same under the new rules. Without that, a contract that "never changes" is worth only as much as those who decide about the rules.
4. *How many steps the conversion of a topic takes at most* for so many rows. A replica has a fixed ceiling, the same everywhere.
5. *The conversion cannot fail* on any state that the old rules can reach. Otherwise a member could bring the state into a form on which it fails, and so block every change, repairs included.

Lean proves these of its own version of the rules and of the conversion. That the module does the same rests on comparison runs, as for the kernel. Programs that a group wrote itself come with no such proof, and a client can only say so (§7).

**If taking over fails,** because the module does not know the one before it, or because the conversion fails, the change does not take effect: the program before it goes on running, and everybody sees `PROGRAM_NOT_ADOPTED` with the reason. All replicas come to that alike, since it follows from the log alone. Only a refusal by the module, a fault in it or its own limit counts as that. If a device lacks memory or content, that is its own trouble, and it tries again. Whoever proposes or endorses a change is told beforehand, because their own replica tries it on the present state (`trial`).

## 6. What a transaction was signed for

A person signs after seeing what a transaction does. Under other rules the same bytes may do something else. So **an intent names the rules it was signed for**, as the hash of module and config. *Not built:* today an intent names only its ledger. The config holds only what waits (§4). **By default it stays good after an upgrade.** An accepted change should not undo what somebody signed only because they were not looking.

- *Under later rules* it is carried out if the new program says that it reads this form of intent (`adopts`), and refused otherwise (`intent:other_rules`), without effect. The intent's own limits hold as before: what it spends at most and until when it is good. **If the price has gone up,** whoever enters it pays no more than the `most` that they signed with the entry ([Spec 20 §2.5](20-FOUNDATION-COMPLETENESS.md), built). **Whose account falls, by how much at most, and who gets it, is read as the rules say that it was signed for,** never as later ones do. Otherwise new rules could read any old signature as leave to take everything. What a contract in it does, and what else follows, the new rules say. That is the price of the default, and the waiting time is there so that people can look first.
- *Only under these rules* is what a careful person chooses, for one intent or for all of theirs. Then a change refuses it. It needs no field of its own: `rules` is then the same hash under another name (`chronolog-ledger/rules-only/v1`).
- *So the state keeps the rules there have been:* a topic `rules/<hash>` for each, with the time from which it was first in force, and its price. It is written once and never changes, so nobody waits for it, and everybody can tell earlier rules from unknown ones. An entry names the hash itself, so this read follows from its bytes.
- *Rules older than those it was signed for* never carry it out.
- *If it was refused for the change,* the device draws it up again. It asks its person only if `trial` now shows another result than the one they agreed to.
- *Beforehand,* a device says which open offers and agreements a waiting change would refuse or change, by trying them under the new program.

**Nobody pays twice by signing again.** If the first was accepted under the old rules after all, a second one would go through as well. So every transaction has a `once` ([14-TOPICS.md](14-TOPICS.md) §3), and the one drawn up again keeps it. Then its mark refuses the second, also across a change of program, since the marks go over with everything else (§5).

Things signed to last, such as an agreement or an offer, rest on contracts in the ledger's `programs` table. **A new version never changes what a contract that is already there decides.** A contract is a WebAssembly program, named by the hash of its bytes, and Chronolog's host runs it and counts what it takes. The ledger's version has no part in that. What a new version could change is the question a contract is asked and the price of an ask. So the form of the question stands in the signed intent's version, and a contract asked for under an old price still gets the units its asker named.

## 7. Any program, and what a client says about it

**A ledger belongs to its log.** The rules are in the log, and Chronolog runs them. So every program that a log's own authority has bound runs, whoever wrote it. No release of ours has to know it, no server has to allow it, and a group may have rules of its own.

**It cannot harm the device that runs it.** That is what makes this safe to say, and it rests on the limits of [11-BATCH-PROGRAMS.md](11-BATCH-PROGRAMS.md) alone, never on who wrote the module: it has no imports, so no clock, network, files or keys of the device; its work is metered (§5 there) and its memory bounded; and it sees nothing but the state of its own topic and the facts sent to it. In a private ledger it is given that state's key, and has no way to send it anywhere but into its own answers. Bad rules can ruin the ledger they are the rules of, and nothing else.

**A client reads and writes through named interfaces.** A program says which it offers, by name and version, such as `ledger/read/1` for balances, rows, things, definitions and requests, and `ledger/transaction/1` for the form of what is signed. The client asks the program (`query`) and never goes into its tables. So it works with every program that offers an interface it speaks, and a new layout or new rules do not touch it. If the program offers none, the client goes on folding, so roots and finality stay right, and says by name what is missing (`LEDGER_INTERFACE_UNKNOWN`, with the names). It refuses nothing for good.

**What a person sees before signing comes from the program itself.** The client runs the transaction on the present state (`trial`) and shows what changes for that person, by comparing the roots before and after (`changes`). That is true under any rules. The words a client has for the kit's own contracts come on top.

**The hashes a package ships are a label.** Its file `programs.json` has a line for each release: the module's hash, the version, what it `adopts`, and its interfaces. By it a client can say "ledger 1.3" or "rules of its own". It never decides whether a ledger runs, can be read, or can be paid from.

- Whoever takes value from outside goes along with an accepted change by default, and a waiting one (§4) tells them in time. Whoever wants to look at each version first names module hashes themselves. They then stop at a change until they have named the new one.
- A client says when the rules are not of a known release, since nobody here has looked at those. That is a remark and no warning sign: a group that wrote its own rules did nothing wrong.

**What a new client checks at the first binding.** Today every replica builds the genesis state again, so that nobody can start a ledger with value nobody issued. The module does that itself: the binding names a genesis and never a state, and `start` makes the first root from it. A rebind names neither. With rules of its own a ledger can of course issue what those rules allow, and that is what the label is for.

## 8. Vaults

A checked vault at home knows the away ledger by its rules ([07-DISPUTES.md](07-DISPUTES.md) §8), and with this spec that means by the module's hash and the config.

- **Judging an old step.** Home has to run the module the away ledger had at that step. The vault names its hash, so the module has to be content of home's log for as long as the vault is open, and whoever opens the vault puts it there. Home's own program then need not contain any other version of the rules, and a home that changes its program loses nothing: the vaults it has go on with the modules they name. That replaces "a home has to keep the old kernel" in §8 there.
- **What such a judgment costs, and where it ends.**
  - *The module's own measure.* Home runs the shown step, alone and in a fresh instance, with the module's own `guard` (from its `about`) and its own `bound`: with exactly what the away ledger ran it with. So a step that ended there ends here, and one that hit the guard there hits it here, with the same outcome.
  - *Home's ceiling.* A foreign module could name any guard. So home has one of its own: what 4,000,000 units may do at home's guard, twice over. It is no measure of the step, only the point where home stops.
  - *Past the ceiling there is no answer.* The same if the instance runs out of memory or answers nonsense. That is `null`: **it convicts nobody**, and is no refusal of the transaction either ([07-DISPUTES.md](07-DISPUTES.md) §3). Nor is it a fault of the device, or a bad module could stop home.
  - *So a module has to fit before anybody relies on it.* If its `guard`, for the largest transaction it takes, comes to more than the ceiling, no vault may name it. That is checked once, when the vault is opened. Of a module that fits, every step can be shown.
  - *What it costs home* is known from the bytes: the step's own bytes and the 4,000,000 units.
  - *No judge inside a judge.* A judged module may not ask for another. A checkable ledger holds no checked vaults anyway.
  - *The host answers before judging starts,* as with signatures, and keeps the verdict by the hashes of module, config, root, fact and evidence.
  - In Lean the judge is a parameter already. The theorems about vaults then say "by the rules of the module the vault names", whatever they are. That these are a ledger's rules is proved only of our own modules.
- **When the away ledger changes its program, its vaults follow,** if the change was known for as long as the vault's terms ask, at least four days by default. Nobody has to do anything for it. How a vault goes over, how somebody is taken out before a change even while they are away, what home holds to whatever the new rules say, and what risk is left stand in [07-DISPUTES.md](07-DISPUTES.md) §8.1. It is not built yet.
- **Until it is, vaults close,** by the last state that stood under the old rules. So does a vault later, when a change came with too little notice. `LedgerSession.propose` keeps refusing a change that would close a vault, unless the caller says it knows (`VAULT_WOULD_CLOSE`).
- **What can be claimed under the old rules** stays claimable before the change and after it, for as long as the vault is open: every step up to the last root under the old program, judged by the module the vault named for it. *To be proved:* such a claim can stand whenever it is made, an exit in it is paid once, and a deposit that comes too late goes back to whoever made it.
- **Following means trusting the new rules as far as home does not check them itself.** Two thirds of a committee could name rules that pay out to them what others own. Home's own check of balances, persons and devices is there against that, and no vault follows before it is built. What lies inside contracts it does not protect.

## 9. What this needs of Chronolog

Today a rebind keeps the topic's state and runs the new program from its own position on, and a proposal takes effect at the endorsement that completes it. Missing are:

1. `noticeMs` in the domain's record, the effective time of a change, and the waiting change among what a session shows;
2. a batch that ends before a change takes effect, and a header that names the module each batch ran with;
3. `adopts` in the answer `about`, and the message `adopt`, in the interface for batch programs, and what a topic does when taking over fails;
4. a judge that runs a module other than the one that asks: a fourth kind of `needs`, answered by the host with the verdict (§8 says at what price and under which guard);
5. keeping the modules of all earlier stretches as content for as long as anybody replays them, and those of open vaults.

None of it is about money, so other programs on a log can use all of it.

## 10. Before it ships

- A ledger is made with version A, used, changed to B with a conversion and then to C without, by voters. A replica that was offline all the time, one that starts from a checkpoint, and one that replays from the genesis come to the same roots.
- The same with a change that is replaced while it waits, one that is withdrawn, one that cannot take over, and a shortened waiting time.
- A payment signed for A is carried out under B at A's price if that was lower. One signed for A only, one whose form B does not read, and one signed for B but placed under A are refused by name.
- A client that never heard of B's hash reads balances and pays under B, since B offers the same interfaces, and labels it as rules of its own. With a program that offers none of them it folds on and names what is missing.
- A module that loops, asks for memory without end, answers nonsense or gives another root on a second run stops nothing but its own ledger, and tells nobody a key.
- An exit begun under A before the change is paid after it.
- A payment accepted under A at the last moment, and drawn up again for B with the same `once`, is paid once.
- New rules that read an old payment as going to somebody else, or as a larger one, do not get it carried out that way. *Still to be designed:* who holds them to it inside the ledger. For vaults home does (Spec 07 §8.1).
- In Lean: the waiting time (§4), the three statements of each release (§5), the same question for every contract (§6), and what a vault can still be shown (§8).
- In TLA+: all replicas switch at the same place, also when the change and the transactions reach them in different orders.

## 11. Settled in review, and open

- The default is 14 days where there are voters, and 0 where one owner decides alone, since that owner is trusted with everything anyway. An interface always shows it.
- `sources` wait. They decide whose word counts, which is as good as a rule. `roles` go: nobody who runs the log decides who may act in the ledger.
- What was signed stays good after a change, of the config as of the program (§6). Refusing it was simpler, and would have made everybody sign again what was under way.
- The ledger's rules can bear a judge that runs another module (§8), by that module's own measure and under a ceiling of home's.
