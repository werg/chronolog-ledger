--------------------------- MODULE ForcedInclusion ---------------------------
(* What a committee must put into its next batch (docs/specs/10-MEMBER-CONSENSUS.md).

   A certificate of height h carries, beside each member's vote, a list of entries that member holds and
   that no batch up to h has. Whatever members of enough weight name must stand in batch h + 1, or honest
   members do not vote for it. The agreement itself is taken as given: one batch a height, certified by
   more than two thirds of the weight. The adversary picks the proposer's batch, which members certify
   it, when each member receives an entry, and what the dishonest members put on their lists.

   - NothingLeftOut: a person's entries that all honest members of the committee held when batch h was certified, the
     person's first at the least, are placed by h + 1.
   - NoPhantom: whatever must be included is held by an honest member, so an honest proposer can always
     get it and dishonest members cannot make the ledger wait for something that does not exist.

   The committee may change between two batches. The one that signed the lists weighs them (Weigher
   "signed"); in the mutant "next" the new one does.

   Rule "third" is the design. "one" (a single name is enough) and "quorum" (it takes two thirds) are
   mutants, and so is "liars", a committee of five with two dishonest members. *)
EXTENDS Integers, FiniteSets, TLC

CONSTANTS Honest, Byz, HonestWeight, ByzWeight, NEntries, ListMax, MaxHeight, Rule,
  Before, After,            \* who orders the first batch, and who the later ones
  Weigher                   \* which committee weighs the lists of a batch

Members == Honest \cup Byz
Entries == 1..NEntries
Phantom == 0                       \* named by liars, held by nobody
Person(e) == IF e = NEntries THEN "b" ELSE "a"
People == {Person(e) : e \in Entries}
ASSUME ListMax >= Cardinality(People)

Committee(h) == IF h <= 1 THEN Before ELSE After
ASSUME Before \cup After = Members

WeightOf(S) == HonestWeight * Cardinality(S \cap Honest) + ByzWeight * Cardinality(S \cap Byz)
IsQuorum(S, c) == S \subseteq c /\ 3 * WeightOf(S) > 2 * WeightOf(c)
Enough(S, c) == CASE Rule = "third"  -> 3 * WeightOf(S \cap c) > WeightOf(c)
                  [] Rule = "one"    -> S \cap c # {}
                  [] Rule = "quorum" -> IsQuorum(S \cap c, c)

VARIABLES height, placed, held, listed, owed, missed
vars == <<height, placed, held, listed, owed, missed>>

\* A person's first entry among P: the one an honest list never leaves out
First(P) == {e \in P : \A d \in P : Person(d) = Person(e) => e <= d}
HonestLists(P) == {L \in SUBSET P : First(P) \subseteq L /\ Cardinality(L) <= ListMax}
LiarLists == {L \in SUBSET (Entries \cup {Phantom}) : Cardinality(L) <= ListMax}

\* What the certificate in hand demands of the next batch
Required == {e \in Entries \cup {Phantom} :
  Enough({m \in DOMAIN listed : e \in listed[m]}, Committee(IF Weigher = "signed" THEN height ELSE height + 1))} \ placed

TypeOK == /\ height \in 0..MaxHeight
          /\ placed \subseteq Entries
          /\ held \in [Honest -> SUBSET Entries]
          /\ DOMAIN listed \subseteq Members
          /\ owed \subseteq Entries
          /\ missed \in BOOLEAN

Init == /\ height = 0 /\ placed = {} /\ held = [m \in Honest |-> {}]
        /\ listed = <<>> /\ owed = {} /\ missed = FALSE

Receive == \E m \in Honest : \E e \in Entries \ held[m] :
  /\ held' = [held EXCEPT ![m] = @ \cup {e}]
  /\ UNCHANGED <<height, placed, listed, owed, missed>>

\* Members Q certify batch B. The honest ones among them hold it and found it to have what it must.
Certify == \E Q \in SUBSET Committee(height + 1), B \in SUBSET (Entries \ placed) :
  /\ height < MaxHeight
  /\ IsQuorum(Q, Committee(height + 1))
  /\ Q \cap Honest # {} => Required \subseteq B
  /\ \A m \in Q \cap Honest : B \subseteq held[m]
  /\ LET now == placed \cup B
         Pending(m) == held[m] \ now
     IN /\ placed' = now
        /\ \E h \in [Q \cap Honest -> SUBSET Entries], l \in [Q \cap Byz -> LiarLists] :
             /\ \A m \in Q \cap Honest : h[m] \in HonestLists(Pending(m))
             /\ listed' = h @@ l
        \* Every honest member's list has it: it is the person's first wherever it is held
        /\ owed' = {e \in Entries : \A m \in Honest \cap Committee(height + 1) : e \in First(Pending(m))}
        /\ missed' = (missed \/ ~(owed \subseteq now))
  /\ height' = height + 1
  /\ UNCHANGED held

Next == Receive \/ Certify
Spec == Init /\ [][Next]_vars

NothingLeftOut == ~missed
NoPhantom == Required \subseteq UNION {held[m] : m \in Honest}

Symmetry == Permutations(Honest)
Staying == Permutations(Honest \cap Before \cap After)
=============================================================================
