---------------------------- MODULE AdmissionTree ----------------------------
(* Identity tree admission contract safety laws (Spec 31, Design T §6.4 & §3.3.1):
   - Law1_Solvent: held funds >= bonds + deposits + pool, with exact held-bond and
     open-deposit accounting;
   - Law2_CountsExact: every place's `size` equals the exact count of filling
     (`live` or `dormant`) places in its local subtree (itself included), and
     `open` equals the exact count of held bonds it posted;
   - Law3_UniqueIdentity: every place ever made (`st[p] # "none"`, whatever its
     state including `left` and `struck`) owns a distinct permanent identity key
     in `whoMap`, and no two places share one;
   - Law7_PenaltiesStay: no ask makes a penalty shorter or clears `complicit`;
   - Law8_VerdictRequired: no place is `struck` without a shown `struck` verdict,
     and no bond is `slashed` except by a shown `struck` verdict, 13 epochs of
     silence begun by a shown `silent` verdict, or a struck/complicit poster.

   Each mutant config leaves one guard out
   (`Fault \in {"law1", "law2", "law3", "law7", "law8"}`)
   and must violate its corresponding invariant in both TLC and TLA-ts. *)
EXTENDS Integers, FiniteSets

CONSTANTS Fault, Places

Keys == Places
Fee == 1
Bond == 2
Deposit == 2

VARIABLES
  st,           \* place state: "none" | "live" | "dormant" | "lapsed" | "left" | "struck"
  parent,       \* voucher place id (0 for founder / unadmitted)
  who,          \* identity key id (0 when unadmitted)
  whoMap,       \* permanent key -> place id (0 when never used)
  bst,          \* bond state: "none" | "young" | "mature" | "back" | "slashed"
  silent,       \* silence state: "none" | "waiting" | "due"
  hasCase,      \* whether an open challenge case exists on the place
  size,         \* cached filling subtree size
  open,         \* cached count of held bonds posted by this place
  complicit,    \* whether a shown verdict found this place complicit
  wasComp,      \* ghost: whether this place was ever found complicit
  pen,          \* penalty level: 0 = none, 1 = returned/barred, 2 = complicit
  maxPen,       \* ghost: highest penalty level ever reached
  verdictShown, \* highest shown judge verdict for this place: "none" | "silent" | "struck"
  balance,      \* contract asset balance
  bonds,        \* total held bonds tracked in money state
  deposits,     \* total open challenge deposits tracked in money state
  pool          \* pool funds available for payouts

vars == <<st, parent, who, whoMap, bst, silent, hasCase, size, open,
          complicit, wasComp, pen, maxPen, verdictShown,
          balance, bonds, deposits, pool>>

ASSUME Fault \in {"none", "law1", "law2", "law3", "law7", "law8"}
ASSUME 1 \in Places /\ 2 \in Places

IsHeld(p) == bst[p] \in {"young", "mature"}
IsFilling(s) == s \in {"live", "dormant"}

\* For a tree of up to 3 places rooted at founder 1, max path length is 2 edges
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
  /\ wasComp = [p \in Places |-> FALSE]
  /\ pen = [p \in Places |-> 0]
  /\ maxPen = [p \in Places |-> 0]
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
  /\ UNCHANGED <<silent, hasCase, complicit, wasComp, pen, maxPen, verdictShown, deposits>>

Leave(p) ==
  /\ p # 1
  /\ st[p] = "live"
  /\ ~hasCase[p]
  /\ st' = [st EXCEPT ![p] = "left"]
  /\ size' = AddSize(p, -1)
  /\ UNCHANGED <<parent, who, whoMap, bst, silent, hasCase, open,
                 complicit, wasComp, pen, maxPen, verdictShown,
                 balance, bonds, deposits, pool>>

Return(p) ==
  /\ st[p] = "left"
  /\ ~hasCase[p]
  /\ silent[p] = "none"
  /\ st' = [st EXCEPT ![p] = "live"]
  /\ size' = AddSize(p, 1)
  /\ bst' = IF bst[p] = "mature" THEN [bst EXCEPT ![p] = "young"] ELSE bst
  /\ complicit' = IF Fault = "law7" THEN [complicit EXCEPT ![p] = FALSE] ELSE complicit
  /\ pen' = IF Fault = "law7"
              THEN [pen EXCEPT ![p] = 0]
              ELSE [pen EXCEPT ![p] = IF @ < 1 THEN 1 ELSE @]
  /\ maxPen' = [maxPen EXCEPT ![p] = IF @ < 1 THEN 1 ELSE @]
  /\ UNCHANGED <<parent, who, whoMap, silent, hasCase, open, wasComp,
                 verdictShown, balance, bonds, deposits, pool>>

Challenge(p) ==
  /\ ~hasCase[p]
  /\ (p = 1 => st[2] # "none")
  /\ (st[p] \in {"live", "dormant", "lapsed"} \/ (st[p] = "left" /\ IsHeld(p)))
  /\ hasCase' = [hasCase EXCEPT ![p] = TRUE]
  /\ balance' = balance + Deposit
  /\ deposits' = deposits + Deposit
  /\ UNCHANGED <<st, parent, who, whoMap, bst, silent, size, open,
                 complicit, wasComp, pen, maxPen, verdictShown, bonds, pool>>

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
     /\ size' = IF IsFilling(st[p]) THEN AddSize(p, -1) ELSE size
     /\ bst' = IF held THEN [bst EXCEPT ![p] = "slashed"] ELSE bst
     /\ open' = IF held /\ par # 0 THEN [open EXCEPT ![par] = @ - 1] ELSE open
     /\ complicit' = IF isComp /\ par # 0 THEN [complicit EXCEPT ![par] = TRUE] ELSE complicit
     /\ wasComp' = IF isComp /\ par # 0 THEN [wasComp EXCEPT ![par] = TRUE] ELSE wasComp
     /\ pen' = IF isComp /\ par # 0 THEN [pen EXCEPT ![par] = 2] ELSE pen
     /\ maxPen' = IF isComp /\ par # 0 THEN [maxPen EXCEPT ![par] = 2] ELSE maxPen
     /\ verdictShown' = [verdictShown EXCEPT ![p] = "struck"]
     /\ balance' = balance - Deposit - (IF held THEN half ELSE 0)
     /\ deposits' = deposits - Deposit
     /\ bonds' = IF held THEN bonds - Bond ELSE bonds
     /\ pool' = IF held THEN pool + (Bond - half) ELSE pool
     /\ UNCHANGED <<parent, who, whoMap>>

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
  /\ UNCHANGED <<parent, who, whoMap, bst, size, open, complicit, wasComp, pen, maxPen,
                 bonds, pool>>

VerdictAnswered(p) ==
  /\ p # 1
  /\ hasCase[p]
  /\ st[p] \in {"live", "dormant", "lapsed", "left"}
  /\ st' = [st EXCEPT ![p] = "live"]
  /\ hasCase' = [hasCase EXCEPT ![p] = FALSE]
  /\ silent' = [silent EXCEPT ![p] = "none"]
  /\ size' = IF st[p] \in {"lapsed", "left"} THEN AddSize(p, 1) ELSE size
  /\ balance' = balance - Deposit
  /\ deposits' = deposits - Deposit
  /\ UNCHANGED <<parent, who, whoMap, bst, open, complicit, wasComp, pen, maxPen,
                 verdictShown, bonds, pool>>

Tick ==
  /\ \E p \in Places : bst[p] = "young" \/ silent[p] = "waiting"
  /\ bst' = [p \in Places |-> IF bst[p] = "young" THEN "mature" ELSE bst[p]]
  /\ silent' = [p \in Places |-> IF silent[p] = "waiting" THEN "due" ELSE silent[p]]
  /\ UNCHANGED <<st, parent, who, whoMap, hasCase, size, open, complicit, wasComp,
                 pen, maxPen, verdictShown, balance, bonds, deposits, pool>>

SettleLapse(p) ==
  /\ ~hasCase[p]
  /\ st[p] \in {"dormant", "left"}
  /\ (Fault = "law8" => (silent[p] = "due" \/ (st[p] = "left" /\ IsHeld(p))))
  /\ (Fault # "law8" => silent[p] = "due")
  /\ LET held == IsHeld(p)
         par == parent[p]
     IN
     /\ st' = [st EXCEPT ![p] = "lapsed"]
     /\ silent' = [silent EXCEPT ![p] = "none"]
     /\ size' = IF st[p] = "dormant" THEN AddSize(p, -1) ELSE size
     /\ bst' = IF held THEN [bst EXCEPT ![p] = "slashed"] ELSE bst
     /\ open' = IF held /\ par # 0 THEN [open EXCEPT ![par] = @ - 1] ELSE open
     /\ bonds' = IF held THEN bonds - Bond ELSE bonds
     /\ pool' = IF held THEN pool + Bond ELSE pool
     /\ UNCHANGED <<parent, who, whoMap, hasCase, complicit, wasComp, pen, maxPen,
                    verdictShown, balance, deposits>>

SettleBond(p) ==
  /\ ~hasCase[p]
  /\ bst[p] = "mature"
  /\ silent[p] = "none"
  /\ parent[p] # 0
  /\ st[parent[p]] # "struck"
  /\ ~complicit[parent[p]]
  /\ st' = IF st[p] = "left" THEN [st EXCEPT ![p] = "lapsed"] ELSE st
  /\ bst' = [bst EXCEPT ![p] = "back"]
  /\ open' = [open EXCEPT ![parent[p]] = @ - 1]
  /\ bonds' = bonds - Bond
  /\ balance' = balance - Bond
  /\ UNCHANGED <<parent, who, whoMap, silent, hasCase, size, complicit, wasComp,
                 pen, maxPen, verdictShown, deposits, pool>>

MarkChild(p) ==
  /\ parent[p] # 0
  /\ IsHeld(p)
  /\ (st[parent[p]] = "struck" \/ complicit[parent[p]])
  /\ st' = IF st[p] = "left" THEN [st EXCEPT ![p] = "lapsed"] ELSE st
  /\ bst' = [bst EXCEPT ![p] = "slashed"]
  /\ open' = [open EXCEPT ![parent[p]] = @ - 1]
  /\ bonds' = bonds - Bond
  /\ pool' = pool + Bond
  /\ UNCHANGED <<parent, who, whoMap, silent, hasCase, size, complicit, wasComp,
                 pen, maxPen, verdictShown, balance, deposits>>

PayPool ==
  /\ balance >= 1
  /\ (Fault # "law1" => pool >= 1)
  /\ balance' = balance - 1
  /\ pool' = IF pool >= 1 THEN pool - 1 ELSE 0
  /\ UNCHANGED <<st, parent, who, whoMap, bst, silent, hasCase, size, open,
                 complicit, wasComp, pen, maxPen, verdictShown, bonds, deposits>>

Next ==
  \/ \E v \in Places, p \in Places, k \in Keys : Admit(v, p, k)
  \/ \E p \in Places : Leave(p)
  \/ \E p \in Places : Return(p)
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

\* Law 3: one identity key leads to one place, whatever its state (permanent for life)
Law3_UniqueIdentity ==
  /\ \A p \in Places : st[p] # "none" => (who[p] \in Keys /\ whoMap[who[p]] = p)
  /\ \A p \in Places, q \in Places :
       (p # q /\ st[p] # "none" /\ st[q] # "none") => who[p] # who[q]
  /\ \A k \in Keys : whoMap[k] # 0 => (st[whoMap[k]] # "none" /\ who[whoMap[k]] = k)

\* Law 7: no ask makes a penalty shorter or clears `complicit`
Law7_PenaltiesStay ==
  \A p \in Places :
    /\ (wasComp[p] => complicit[p])
    /\ pen[p] >= maxPen[p]

\* Law 8: without a shown verdict nobody is struck, and no bond is slashed
Law8_VerdictRequired ==
  \A p \in Places :
    /\ (st[p] = "struck" => verdictShown[p] = "struck")
    /\ (bst[p] = "slashed" =>
         \/ verdictShown[p] \in {"struck", "silent"}
         \/ (parent[p] # 0 /\ (st[parent[p]] = "struck" \/ wasComp[parent[p]])))
==============================================================================
