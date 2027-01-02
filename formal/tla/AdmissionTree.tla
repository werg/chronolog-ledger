---------------------------- MODULE AdmissionTree ----------------------------
(* Identity tree admission contract safety laws (Spec 31, Design T §6.4 & §3.3.1):
   - Law1_Solvent: balance >= bonds + deposits + pool, with exact held-bond and
     open-deposit accounting;
   - Law2_CountsExact: every place's `size` equals the exact count of filling
     (`live` or `dormant`) places in its local subtree (itself included), and
     `open` equals the exact count of held bonds it posted;
   - Law3_UniqueIdentity: every active (`live`, `dormant`, `lapsed`) place owns
     a distinct identity key in `whoMap`, and `left`/`struck` places hold none;
   - Law7_VerdictRequired: no place is `struck` without a shown `struck` verdict,
     and no bond is `slashed` except by a shown `struck` verdict, 13 epochs of
     silence begun by a shown `silent` verdict, or a struck/complicit poster.

   Each mutant config leaves one guard out (`Fault \in {"law1", "law2", "law3", "law7"}`)
   and must violate its corresponding invariant in both TLC and TLA-ts. *)
EXTENDS Integers, FiniteSets

CONSTANTS Fault

Places == 1..3
Keys == 1..3
Fee == 1
Bond == 2
Deposit == 2

VARIABLES
  st,           \* place state: "none" | "live" | "dormant" | "lapsed" | "left" | "struck"
  parent,       \* voucher place id (0 for founder / unadmitted)
  who,          \* identity key id (0 when unadmitted)
  whoMap,       \* active key -> place id (0 when free)
  bst,          \* bond state: "none" | "young" | "mature" | "back" | "slashed"
  silent,       \* silence state: "none" | "waiting" | "due"
  hasCase,      \* whether an open challenge case exists on the place
  size,         \* cached filling subtree size
  open,         \* cached count of held bonds posted by this place
  complicit,    \* whether a shown verdict found this place complicit
  verdictShown, \* highest shown judge verdict for this place: "none" | "silent" | "struck"
  balance,      \* contract asset balance
  bonds,        \* total held bonds tracked in money state
  deposits,     \* total open challenge deposits tracked in money state
  pool          \* pool funds available for payouts

vars == <<st, parent, who, whoMap, bst, silent, hasCase, size, open,
          complicit, verdictShown, balance, bonds, deposits, pool>>

ASSUME Fault \in {"none", "law1", "law2", "law3", "law7"}

IsHeld(p) == bst[p] \in {"young", "mature"}
IsFilling(s) == s \in {"live", "dormant"}
IsActive(s) == s \in {"live", "dormant", "lapsed"}

\* For a 3-place tree rooted at founder 1, max path length is 2 edges
IsDesc(a, q) ==
  \/ q = a
  \/ parent[q] = a
  \/ (parent[q] # 0 /\ parent[parent[q]] = a)

Ancestors(p) == {a \in Places : IsDesc(a, p)}
AddSize(p, d) == [x \in Places |-> IF x \in Ancestors(p) THEN size[x] + d ELSE size[x]]

Init ==
  /\ st = [p \in Places |-> IF p = 1 THEN "live" ELSE "none"]
  /\ parent = [p \in Places |-> 0]
  /\ who = [p \in Places |-> IF p = 1 THEN 1 ELSE 0]
  /\ whoMap = [k \in Keys |-> IF k = 1 THEN 1 ELSE 0]
  /\ bst = [p \in Places |-> IF p = 1 THEN "back" ELSE "none"]
  /\ silent = [p \in Places |-> "none"]
  /\ hasCase = [p \in Places |-> FALSE]
  /\ size = [p \in Places |-> IF p = 1 THEN 1 ELSE 0]
  /\ open = [p \in Places |-> 0]
  /\ complicit = [p \in Places |-> FALSE]
  /\ verdictShown = [p \in Places |-> "none"]
  /\ balance = 0
  /\ bonds = 0
  /\ deposits = 0
  /\ pool = 0

Admit(v, p, k) ==
  /\ st[p] = "none"
  /\ (p = 2 \/ (p = 3 /\ st[2] # "none"))
  /\ (p = 2 => k \in {1, 2})
  /\ (p = 3 => k \in {2, 3})
  /\ st[v] = "live"
  /\ ~hasCase[v]
  /\ ~complicit[v]
  /\ (parent[v] # 0 => (st[parent[v]] # "struck" /\ ~complicit[parent[v]]))
  /\ (Fault # "law3" => whoMap[k] = 0)
  /\ st' = [st EXCEPT ![p] = "live"]
  /\ parent' = [parent EXCEPT ![p] = v]
  /\ who' = [who EXCEPT ![p] = k]
  /\ whoMap' = [whoMap EXCEPT ![k] = p]
  /\ bst' = [bst EXCEPT ![p] = "young"]
  /\ size' = [x \in Places |-> IF x = p \/ x \in Ancestors(v) THEN size[x] + 1 ELSE size[x]]
  /\ open' = IF Fault = "law2" THEN open ELSE [open EXCEPT ![v] = @ + 1]
  /\ balance' = balance + Fee + Bond
  /\ bonds' = bonds + Bond
  /\ pool' = pool + Fee
  /\ UNCHANGED <<silent, hasCase, complicit, verdictShown, deposits>>

Leave(p) ==
  /\ p # 1
  /\ st[p] \in {"live", "lapsed"}
  /\ ~hasCase[p]
  /\ st' = [st EXCEPT ![p] = "left"]
  /\ whoMap' = IF who[p] \in Keys /\ whoMap[who[p]] = p THEN [whoMap EXCEPT ![who[p]] = 0] ELSE whoMap
  /\ size' = IF st[p] = "live" THEN AddSize(p, -1) ELSE size
  /\ UNCHANGED <<parent, who, bst, silent, hasCase, open, complicit, verdictShown,
                 balance, bonds, deposits, pool>>

Challenge(p) ==
  /\ ~hasCase[p]
  /\ (p = 1 => st[2] # "none")
  /\ (st[p] \in {"live", "dormant", "lapsed"} \/ (st[p] = "left" /\ IsHeld(p)))
  /\ hasCase' = [hasCase EXCEPT ![p] = TRUE]
  /\ balance' = balance + Deposit
  /\ deposits' = deposits + Deposit
  /\ UNCHANGED <<st, parent, who, whoMap, bst, silent, size, open, complicit,
                 verdictShown, bonds, pool>>

VerdictStruck(p, isComp) ==
  /\ hasCase[p]
  /\ st[p] # "struck"
  /\ (isComp => (parent[p] # 0 /\ st[parent[p]] # "struck" /\ ~complicit[parent[p]]))
  /\ LET held == IsHeld(p)
         half == Bond \div 2
         par == parent[p]
     IN
     /\ st' = [st EXCEPT ![p] = "struck"]
     /\ hasCase' = [hasCase EXCEPT ![p] = FALSE]
     /\ silent' = [silent EXCEPT ![p] = "none"]
     /\ whoMap' = IF who[p] \in Keys /\ whoMap[who[p]] = p THEN [whoMap EXCEPT ![who[p]] = 0] ELSE whoMap
     /\ size' = IF IsFilling(st[p]) THEN AddSize(p, -1) ELSE size
     /\ bst' = IF held THEN [bst EXCEPT ![p] = "slashed"] ELSE bst
     /\ open' = IF held /\ par # 0 THEN [open EXCEPT ![par] = @ - 1] ELSE open
     /\ complicit' = IF isComp /\ par # 0 THEN [complicit EXCEPT ![par] = TRUE] ELSE complicit
     /\ verdictShown' = [verdictShown EXCEPT ![p] = "struck"]
     /\ balance' = balance - Deposit - (IF held THEN half ELSE 0)
     /\ deposits' = deposits - Deposit
     /\ bonds' = IF held THEN bonds - Bond ELSE bonds
     /\ pool' = IF held THEN pool + (Bond - half) ELSE pool
     /\ UNCHANGED <<parent, who>>

VerdictSilent(p) ==
  /\ p # 1
  /\ hasCase[p]
  /\ st[p] \in {"live", "dormant", "left"}
  /\ st' = [st EXCEPT ![p] = IF st[p] = "left" THEN "left" ELSE "dormant"]
  /\ hasCase' = [hasCase EXCEPT ![p] = FALSE]
  /\ silent' = [silent EXCEPT ![p] = IF silent[p] = "none" THEN "waiting" ELSE silent[p]]
  /\ verdictShown' = [verdictShown EXCEPT ![p] = IF verdictShown[p] = "none" THEN "silent" ELSE verdictShown[p]]
  /\ balance' = balance - Deposit
  /\ deposits' = deposits - Deposit
  /\ UNCHANGED <<parent, who, whoMap, bst, size, open, complicit, bonds, pool>>

VerdictAnswered(p) ==
  /\ p # 1
  /\ hasCase[p]
  /\ st[p] \in {"live", "dormant", "lapsed"}
  /\ st' = [st EXCEPT ![p] = "live"]
  /\ hasCase' = [hasCase EXCEPT ![p] = FALSE]
  /\ silent' = [silent EXCEPT ![p] = "none"]
  /\ size' = IF st[p] = "lapsed" THEN AddSize(p, 1) ELSE size
  /\ balance' = balance - Deposit
  /\ deposits' = deposits - Deposit
  /\ UNCHANGED <<parent, who, whoMap, bst, open, complicit, verdictShown, bonds, pool>>

Tick ==
  /\ \E p \in Places : bst[p] = "young" \/ silent[p] = "waiting"
  /\ bst' = [p \in Places |-> IF bst[p] = "young" THEN "mature" ELSE bst[p]]
  /\ silent' = [p \in Places |-> IF silent[p] = "waiting" THEN "due" ELSE silent[p]]
  /\ UNCHANGED <<st, parent, who, whoMap, hasCase, size, open, complicit,
                 verdictShown, balance, bonds, deposits, pool>>

SettleLapse(p) ==
  /\ ~hasCase[p]
  /\ st[p] \in {"dormant", "left"}
  /\ (Fault = "law7" => (silent[p] = "due" \/ (st[p] = "left" /\ IsHeld(p))))
  /\ (Fault # "law7" => silent[p] = "due")
  /\ LET held == IsHeld(p)
         par == parent[p]
     IN
     /\ st' = IF st[p] = "dormant" THEN [st EXCEPT ![p] = "lapsed"] ELSE st
     /\ silent' = [silent EXCEPT ![p] = "none"]
     /\ size' = IF st[p] = "dormant" THEN AddSize(p, -1) ELSE size
     /\ bst' = IF held THEN [bst EXCEPT ![p] = "slashed"] ELSE bst
     /\ open' = IF held /\ par # 0 THEN [open EXCEPT ![par] = @ - 1] ELSE open
     /\ bonds' = IF held THEN bonds - Bond ELSE bonds
     /\ pool' = IF held THEN pool + Bond ELSE pool
     /\ UNCHANGED <<parent, who, whoMap, hasCase, complicit, verdictShown, balance, deposits>>

SettleBond(p) ==
  /\ ~hasCase[p]
  /\ bst[p] = "mature"
  /\ silent[p] = "none"
  /\ parent[p] # 0
  /\ st[parent[p]] # "struck"
  /\ ~complicit[parent[p]]
  /\ bst' = [bst EXCEPT ![p] = "back"]
  /\ open' = [open EXCEPT ![parent[p]] = @ - 1]
  /\ bonds' = bonds - Bond
  /\ balance' = balance - Bond
  /\ UNCHANGED <<st, parent, who, whoMap, silent, hasCase, size, complicit,
                 verdictShown, deposits, pool>>

MarkChild(p) ==
  /\ parent[p] # 0
  /\ IsHeld(p)
  /\ (st[parent[p]] = "struck" \/ complicit[parent[p]])
  /\ bst' = [bst EXCEPT ![p] = "slashed"]
  /\ open' = [open EXCEPT ![parent[p]] = @ - 1]
  /\ bonds' = bonds - Bond
  /\ pool' = pool + Bond
  /\ UNCHANGED <<st, parent, who, whoMap, silent, hasCase, size, complicit,
                 verdictShown, balance, deposits>>

PayPool ==
  /\ balance >= 1
  /\ (Fault # "law1" => pool >= 1)
  /\ balance' = balance - 1
  /\ pool' = IF pool >= 1 THEN pool - 1 ELSE 0
  /\ UNCHANGED <<st, parent, who, whoMap, bst, silent, hasCase, size, open,
                 complicit, verdictShown, bonds, deposits>>

Next ==
  \/ \E v \in Places, p \in Places, k \in Keys : Admit(v, p, k)
  \/ \E p \in Places : Leave(p)
  \/ \E p \in Places : Challenge(p)
  \/ \E p \in Places, c \in BOOLEAN : VerdictStruck(p, c)
  \/ \E p \in Places : VerdictSilent(p)
  \/ \E p \in Places : VerdictAnswered(p)
  \/ Tick
  \/ \E p \in Places : SettleLapse(p)
  \/ \E p \in Places : SettleBond(p)
  \/ \E p \in Places : MarkChild(p)
  \/ PayPool

Spec == Init /\ [][Next]_vars

\* Law 1: solvency & exact segregation of bonds, deposits, and pool
Law1_Solvent ==
  /\ balance >= bonds + deposits + pool
  /\ bonds = Cardinality({p \in Places : IsHeld(p)}) * Bond
  /\ deposits = Cardinality({p \in Places : hasCase[p]}) * Deposit

\* Law 2: `size` equals filling places in subtree (self included); `open` equals held bonds posted
Law2_CountsExact ==
  \A p \in Places :
    /\ size[p] = Cardinality({q \in Places : IsDesc(p, q) /\ IsFilling(st[q])})
    /\ open[p] = Cardinality({q \in Places : parent[q] = p /\ IsHeld(q)})

\* Law 3: one identity key leads to one active (not left, not struck) place
Law3_UniqueIdentity ==
  /\ \A p \in Places : IsActive(st[p]) => (who[p] \in Keys /\ whoMap[who[p]] = p)
  /\ \A p \in Places, q \in Places :
       (p # q /\ IsActive(st[p]) /\ IsActive(st[q])) => who[p] # who[q]
  /\ \A k \in Keys : whoMap[k] # 0 => (IsActive(st[whoMap[k]]) /\ who[whoMap[k]] = k)

\* Law 7: without a shown verdict nobody is struck, and no bond is slashed
Law7_VerdictRequired ==
  \A p \in Places :
    /\ (st[p] = "struck" => verdictShown[p] = "struck")
    /\ (bst[p] = "slashed" =>
         \/ verdictShown[p] \in {"struck", "silent"}
         \/ (parent[p] # 0 /\ (st[parent[p]] = "struck" \/ complicit[parent[p]])))
==============================================================================
