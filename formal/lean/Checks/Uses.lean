import ChronologLedger

/-! # What rows are good for: sales, loans, rentals, subscriptions

Examples, checked by the kernel's own line, and no laws: those are in `Rows.lean`.

People and contracts: 1 Ada, 2 Ben, 3 Cem, 7 to 9 contracts. Assets: 0 ku, 1 apples, 2 a painting, 3 a watch. -/
namespace Rows

/-! ## What was yours already pays for nothing -/

/-- Bob offers three pictures for 30. Contract 7 holds 30 that are Bob's: their own money on its way back. -/
def ownMoney : State := [{ owner := 2, what := 2, n := 3, by_ := none, pay := 0, least := 30, per := 3, until_ := 30 }, plain 7 0 30]
/-- **Eve can't have the pictures for Bob's own money**: what the thing gives as owed counts for no price. Given as a payment, it would. -/
theorem payout_is_no_price : okB 1 ownMoney [3, 7] [] [⟨3, 0, 3, 3, none, false⟩, ⟨7, 1, 30, 2, none, true⟩] = none ∧
    (okB 1 ownMoney [3, 7] [] [⟨3, 0, 3, 3, none, false⟩, ⟨7, 1, 30, 2, none, false⟩]).isSome := by decide

/-! ## Six uses -/
def holds (o : Option State) (l : List (Place × Asset × Nat)) : Bool := match o with | some s => l.all fun x => have_ s x.1 x.2.1 = x.2.2 | none => false

/-- *Shelf.* Ada's ten apples, at least 5 each; thing 7 may act till day 30. Ben's 16 ku for this one deal: at least 3 apples for 16. -/
def shelf : State := [{ owner := 1, what := 1, n := 10, by_ := some 7, pay := 0, least := 5, per := 1, until_ := 30 },
  { owner := 2, what := 0, n := 16, by_ := some 7, pay := 1, least := 3, per := 16, until_ := 2 }]
theorem sale : holds (okB 1 shelf [2, 7] [] [⟨7, 0, 3, 2, none, false⟩, ⟨7, 1, 15, 1, none, false⟩, ⟨7, 1, 1, 9, none, false⟩]) [(1, 0, 15), (1, 1, 7), (2, 1, 3), (2, 0, 0), (9, 0, 1)] := by decide
/-- Whatever thing 7 answers instead: not for 14, not without Ben's three, and nothing of Ada's to itself. -/
theorem no_sale : okB 1 shelf [2, 7] [] [⟨7, 0, 3, 2, none, false⟩, ⟨7, 1, 14, 1, none, false⟩] = none ∧ okB 1 shelf [2, 7] [] [⟨7, 0, 2, 2, none, false⟩, ⟨7, 1, 15, 1, none, false⟩] = none ∧
  okB 1 shelf [2, 7] [] [⟨7, 0, 1, 7, none, false⟩] = none ∧ okB 30 shelf [2, 7] [] [⟨7, 0, 3, 2, none, false⟩, ⟨7, 1, 15, 1, none, false⟩] = none := by decide

/-- *Matcher.* Two standing offers that name nobody. Cem signs and keeps the one that is over. No program is asked. -/
def offers : State := [{ owner := 1, what := 1, n := 10, by_ := none, pay := 0, least := 5, per := 1, until_ := 30 },
  { owner := 2, what := 0, n := 60, by_ := none, pay := 1, least := 1, per := 6, until_ := 30 }]
theorem matched : holds (okB 1 offers [3] [] [⟨3, 0, 1, 2, none, false⟩, ⟨3, 1, 5, 1, none, false⟩, ⟨3, 1, 1, 3, none, false⟩]) [(1, 0, 5), (2, 1, 1), (3, 0, 1)] := by decide

/-- *Auction.* The painting from 10 up; bids that are bound until the day after. Ben bid 30 and pays Cem's 20. The losers' rows aren't touched. -/
def auction : State := [{ owner := 1, what := 2, n := 1, by_ := some 8, pay := 0, least := 10, per := 1, until_ := 6, bound := true },
  { owner := 2, what := 0, n := 30, by_ := some 8, pay := 2, least := 1, per := 30, until_ := 6, bound := true },
  { owner := 3, what := 0, n := 20, by_ := some 8, pay := 2, least := 1, per := 20, until_ := 6, bound := true }]
theorem sold : holds (okB 5 auction [8] [] [⟨8, 0, 1, 2, none, false⟩, ⟨8, 1, 20, 1, none, false⟩]) [(1, 0, 20), (2, 2, 1), (2, 0, 10), (3, 0, 20)] := by decide
/-- Before the day nobody runs off with a bid; from the day on Cem has it back, and may spend it at once. -/
theorem bids_bind : okB 5 auction [3] [] [⟨3, 2, 20, 3, none, false⟩] = none ∧ (okB 6 auction [3] [] [⟨3, 2, 20, 1, none, false⟩]).isSome := by decide
/-- **What the rows don't see: the painting may go to the lower bid.** Nobody loses by their own word, and still it's unfair. -/
theorem lower_bid_wins : (okB 5 auction [8] [] [⟨8, 0, 1, 3, none, false⟩, ⟨8, 2, 20, 1, none, false⟩]).isSome := by decide

/-- *Rental.* Ben's deposit of 500: thing 9 may give it to Ada or back, until day 60. *Ride:* the fare belongs to the driver already;
thing 9 can only give it back to Ben, until day 3. So silence pays the driver. -/
def deposit : State := [{ owner := 2, what := 0, n := 500, by_ := some 9, only := some 1, per := 1, until_ := 60, bound := true }]
theorem rental : holds (okB 40 deposit [9] [] [⟨9, 0, 80, 1, none, false⟩, ⟨9, 0, 420, 2, none, false⟩]) [(1, 0, 80), (2, 0, 420)] ∧ okB 40 deposit [9] [] [⟨9, 0, 1, 9, none, false⟩] = none ∧
  okB 40 deposit [2] [] [⟨2, 0, 500, 2, none, false⟩] = none ∧ (okB 60 deposit [2] [] [⟨2, 0, 500, 2, none, false⟩]).isSome := by decide
def ride : State := [{ owner := 1, what := 0, n := 20, by_ := some 9, only := some 2, per := 1, until_ := 3, bound := true }]
theorem fare : (okB 2 ride [9] [] [⟨9, 0, 20, 2, none, false⟩]).isSome ∧ okB 2 ride [1] [] [⟨1, 0, 20, 1, none, false⟩] = none ∧ (okB 3 ride [1] [] [⟨1, 0, 20, 1, none, false⟩]).isSome := by decide

/-- *A loan against a pledge is one row, and no program.* Ada lent Ben 100. His watch is hers, and until day 90 he alone may have it for 110. -/
def loan : State := [{ owner := 1, what := 3, n := 1, by_ := some 2, only := some 2, pay := 0, least := 110, per := 1, until_ := 90, bound := true }, plain 2 0 110]
theorem paid_back : holds (okB 80 loan [2] [] [⟨2, 0, 1, 2, none, false⟩, ⟨2, 1, 110, 1, none, false⟩]) [(2, 3, 1), (1, 0, 110)] ∧ okB 80 loan [2] [] [⟨2, 0, 1, 2, none, false⟩, ⟨2, 1, 100, 1, none, false⟩] = none ∧
  okB 80 loan [1] [] [⟨1, 0, 1, 1, none, false⟩] = none ∧ okB 90 loan [2] [] [⟨2, 0, 1, 2, none, false⟩, ⟨2, 1, 110, 1, none, false⟩] = none ∧ (okB 90 loan [1] [] [⟨1, 0, 1, 1, none, false⟩]).isSome := by decide

/-- *A subscription,* or an agent's purse: a row for each month. Two are never taken at once, and what wasn't taken goes back. -/
def subscription : State := [{ owner := 1, what := 0, n := 10, by_ := some 9, only := some 9, from_ := 0, per := 1, until_ := 30 },
  { owner := 1, what := 0, n := 10, by_ := some 9, only := some 9, from_ := 30, per := 1, until_ := 60 }]
theorem monthly : (okB 5 subscription [9] [] [⟨9, 0, 10, 9, none, false⟩]).isSome ∧ okB 5 subscription [9] [] [⟨9, 0, 10, 9, none, false⟩, ⟨9, 1, 10, 9, none, false⟩] = none ∧
  okB 35 subscription [9] [] [⟨9, 0, 10, 9, none, false⟩] = none ∧ (okB 35 subscription [9] [] [⟨9, 1, 10, 9, none, false⟩]).isSome := by decide

/-- **Two holes that the one line closes.** One payment doesn't serve for two rows of Ada's, and her own money doesn't pay her. -/
def two : State := [{ owner := 1, what := 1, n := 5, by_ := none, pay := 0, least := 2, per := 1, until_ := 9 }, { owner := 1, what := 1, n := 5, by_ := none, pay := 0, least := 2, per := 1, until_ := 9 },
  plain 3 0 20, { owner := 1, what := 0, n := 50, by_ := none, only := some 1, per := 1, until_ := 9 }]
theorem no_double : okB 1 two [3] [] [⟨3, 0, 5, 3, none, false⟩, ⟨3, 1, 5, 3, none, false⟩, ⟨3, 2, 10, 1, none, false⟩] = none ∧ (okB 1 two [3] [] [⟨3, 0, 5, 3, none, false⟩, ⟨3, 1, 5, 3, none, false⟩, ⟨3, 2, 20, 1, none, false⟩]).isSome ∧
  okB 1 two [3] [] [⟨3, 0, 5, 3, none, false⟩, ⟨3, 3, 10, 1, none, false⟩] = none := by decide

/-- **What an agent found** when a price was a mere ratio: Ben put in 20 for at least 3 apples, and got 1 for 6. A begun piece costs the whole price, so that's refused now.
Who wants a rate writes `per` 1. -/
def rate : State := [{ owner := 1, what := 1, n := 10, by_ := some 7, pay := 0, least := 5, per := 1, until_ := 30 },
  { owner := 2, what := 0, n := 20, by_ := some 7, pay := 1, least := 3, per := 20, until_ := 2 }]
theorem no_mere_ratio : okB 1 rate [2, 7] [] [⟨7, 0, 1, 2, none, false⟩, ⟨7, 1, 6, 1, none, false⟩] = none ∧ (okB 1 rate [2, 7] [] [⟨7, 0, 3, 2, none, false⟩, ⟨7, 1, 15, 1, none, false⟩]).isSome := by decide
/-- **A strategy buys while the seller sleeps.** 8 is its mandate, a pool with ku of its own; it answers for itself, so no condition of anybody else has to be attached. A stranger gets
nothing out of it. -/
def trade : State := [plain 8 0 500, { owner := 2, what := 5, n := 40, by_ := none, pay := 0, least := 10, per := 1, until_ := 30 }]
theorem seller_sleeps : holds (okB 10 trade [8] [] [⟨8, 0, 50, 2, none, false⟩, ⟨8, 1, 5, 8, none, false⟩]) [(8, 0, 450), (8, 5, 5), (2, 0, 50), (2, 5, 35)] ∧
  okB 10 trade [9] [] [⟨9, 0, 50, 9, none, false⟩] = none := by decide
/-- And: nobody who isn't named takes down an open offer. The kernel of that trial let them. -/
theorem offers_stand : okB 1 offers [3] [] [⟨3, 0, 10, 1, none, false⟩] = none ∧ (okB 1 offers [1] [] [⟨1, 0, 10, 1, none, false⟩]).isSome := by decide

/-! ## Laying a row with conditions -/
/-- *The loan is made.* Ben signs his watch over, with the condition that he may have it back; Ada signs the 100. Both stand in the entry. -/
def before : State := [plain 1 0 100, plain 2 3 1]
def back : Row := { owner := 1, what := 3, n := 1, by_ := some 2, only := some 2, pay := 0, least := 110, until_ := 90, bound := true }
theorem lent : (okB 1 before [1, 2] [] [⟨1, 0, 100, 2, none, false⟩, ⟨2, 1, 1, 1, some back, false⟩]).bind (·[3]?) = some { back with per := 1 } := by decide
/-- *False money.* Cem pays Ada's shelf with 5 that he may take back for nothing. It doesn't count as paid. -/
def trick : State := [{ owner := 1, what := 1, n := 1, by_ := none, pay := 0, least := 5, per := 1, until_ := 30 }, plain 3 0 5]
def mineAgain : Row := { owner := 1, what := 0, n := 5, by_ := some 3, until_ := 999, bound := true }
theorem false_money : okB 1 trick [3] [] [⟨3, 0, 1, 3, none, false⟩, ⟨3, 1, 5, 1, some mineAgain, false⟩] = none ∧ (okB 1 trick [3] [] [⟨3, 0, 1, 3, none, false⟩, ⟨3, 1, 5, 1, none, false⟩]).isSome := by decide
/-- *Round about "only to".* Contract 9 may give Ben's deposit to Ada alone. It can't give it to her so that thing 9 may take it on, nor tie it up on its way back to Ben. -/
def tied (p : Place) : Row := { owner := p, what := 0, n := 500, by_ := some 9, until_ := 999, bound := true }
theorem no_way_round : okB 40 deposit [9] [] [⟨9, 0, 500, 1, some (tied 1), false⟩] = none ∧ okB 40 deposit [9] [] [⟨9, 0, 500, 2, some (tied 2), false⟩] = none := by decide

/-! ## The uses from their first day to their last, with laying

Everybody starts with rows that are simply theirs. A life: day, who said something, what they want, the takes. -/
def live : State → List (Nat × List Place × List (Place × Asset × Option Cond × Nat) × List Take) → Option State
  | s, [] => some s
  | s, (day, said, wants, ts) :: l => (okB day s said wants ts).bind fun s' => live s' l
/-- **Loan.** The watch comes to Ada in the form that she wrote into her want: Ben may have it back for 110 until day 90. Two signatures, no program. -/
def terms : Cond := { by_ := some 2, only := some 2, pay := 0, least := 110, until_ := 90, bound := true }
def lend (c : Row) : Nat × List Place × List (Place × Asset × Option Cond × Nat) × List Take :=
  (0, [1, 2], [(1, 3, some terms, 1), (2, 0, none, 100)], [⟨1, 0, 100, 2, none, false⟩, ⟨2, 1, 1, 1, some c, false⟩])
def start : State := [plain 1 0 100, plain 2 3 1, plain 2 0 10]
theorem loan_paid : holds (live start [lend back, (80, [2], [], [⟨2, 4, 1, 2, none, false⟩, ⟨2, 3, 100, 1, none, false⟩, ⟨2, 2, 10, 1, none, false⟩])]) [(1, 0, 110), (2, 3, 1), (2, 0, 0)] := by decide
theorem loan_not_paid : live start [lend back, (89, [1], [], [⟨1, 4, 1, 1, none, false⟩])] = none ∧
  live start [lend back, (90, [2], [], [⟨2, 4, 1, 2, none, false⟩, ⟨2, 3, 100, 1, none, false⟩, ⟨2, 2, 10, 1, none, false⟩])] = none ∧
  holds (live start [lend back, (90, [1], [], [⟨1, 4, 1, 1, none, false⟩])]) [(1, 3, 1), (2, 0, 110)] := by decide
/-- Ben can't slip in other terms: for 1, or for 110 "for each 0". -/
theorem no_other_terms : live start [lend { back with least := 1 }] = none ∧ live start [lend { back with per := 2 }] = none ∧ live start [lend { back with by_ := none }] = none := by decide
/-- **A loan as a standing offer,** which "only what arrives free counts" couldn't say: Ada lays her 100 for whoever brings a watch *in this form*.
Whoever comes signs alone, and Ada is asleep. Here the terms name nobody: whoever pays 110 gets the watch. `pledger_only` closes that. -/
def anyone : Cond := { by_ := none, pay := 0, least := 110, until_ := 90, bound := true }
def offer : Row := { owner := 1, what := 0, n := 100, by_ := none, pay := 3, least := 1, per := 100, until_ := 50, form := some anyone }
def pledged (c : Cond) : Row := { c with owner := 1, what := 3, n := 1 }
theorem standing_loan : (live start [(0, [1], [], [⟨1, 0, 100, 1, some offer, false⟩]), (5, [2], [], [⟨2, 3, 100, 2, none, false⟩, ⟨2, 1, 1, 1, some (pledged anyone), false⟩])]).isSome ∧
  live start [(0, [1], [], [⟨1, 0, 100, 1, some offer, false⟩]), (5, [2], [], [⟨2, 3, 100, 2, none, false⟩, ⟨2, 1, 1, 1, some (pledged { anyone with least := 1 }), false⟩])] = none ∧
  live start [(0, [1], [], [⟨1, 0, 100, 1, some offer, false⟩]), (5, [2], [], [⟨2, 3, 100, 2, none, false⟩])] = none := by decide
/-- **The same offer, and the watch may go back only to whoever pledged it.** The terms say "whoever lays this", since Ada doesn't know who will come.
The row names Ben from then on, so Cem (3) can't buy it for the 110. -/
def pledger : Cond := { by_ := some layer, only := some layer, pay := 0, least := 110, until_ := 90, bound := true }
theorem pledger_only :
    let s := [plain 1 0 100, plain 2 3 1, plain 3 0 110, plain 2 0 10]
    let l := [(0, [1], [], [⟨1, 0, 100, 1, some { offer with form := some pledger }, false⟩]), (5, [2], [], [⟨2, 4, 100, 2, none, false⟩, ⟨2, 1, 1, 1, some (pledged pledger), false⟩])]
    ((live s l).bind (·[6]?)).map (fun r => (r.owner, r.by_, r.only)) = some (1, some 2, some 2) ∧
    live s (l ++ [(6, [3], [], [⟨3, 6, 1, 3, none, false⟩, ⟨3, 2, 110, 1, none, false⟩])]) = none ∧
    live s (l ++ [(6, [2], [], [⟨2, 6, 1, 2, none, false⟩, ⟨2, 5, 100, 1, none, false⟩, ⟨2, 3, 10, 1, none, false⟩])]) ≠ none ∧
    -- nor may the terms name somebody else as the one who laid it
    live s [(0, [1], [], [⟨1, 0, 100, 1, some { offer with form := some pledger }, false⟩]), (5, [2], [], [⟨2, 4, 100, 2, none, false⟩, ⟨2, 1, 1, 1, some (pledged { pledger with by_ := some 3 }), false⟩])] = none := by decide
/-- **And 90 days from whenever somebody comes.** The same offer, taken on day 5 or on day 40 while Ada sleeps: open until day 95, or 130.
Ada compares what was written, "90 days", and not the day. So Ben can't write a day of his own, not even the same one. -/
def ninety : Cond := { by_ := some layer, only := some layer, pay := 0, least := 110, until_ := 0, days := 90, bound := true }
def town : State := [plain 1 0 100, plain 2 3 1, plain 3 0 110, plain 2 0 10]
def comes (day : Nat) (c : Cond) : List (Nat × List Place × List (Place × Asset × Option Cond × Nat) × List Take) :=
  [(0, [1], [], [⟨1, 0, 100, 1, some { offer with form := some ninety }, false⟩]), (day, [2], [], [⟨2, 4, 100, 2, none, false⟩, ⟨2, 1, 1, 1, some (pledged c), false⟩])]
def back_on (day : Nat) : Nat × List Place × List (Place × Asset × Option Cond × Nat) × List Take :=
  (day, [2], [], [⟨2, 6, 1, 2, none, false⟩, ⟨2, 5, 100, 1, none, false⟩, ⟨2, 3, 10, 1, none, false⟩])
theorem asleep :
    ((live town (comes 5 ninety)).bind (·[6]?)).map (fun r => (r.owner, r.by_, r.until_, r.days)) = some (1, some 2, 95, 0) ∧
    holds (live town (comes 40 ninety ++ [back_on 129])) [(1, 0, 110), (2, 3, 1), (3, 0, 110)] ∧
    live town (comes 40 ninety ++ [back_on 130]) = none ∧
    holds (live town (comes 40 ninety ++ [(130, [1], [], [⟨1, 6, 1, 1, none, false⟩])])) [(1, 3, 1)] ∧ live town (comes 40 ninety ++ [(129, [1], [], [⟨1, 6, 1, 1, none, false⟩])]) = none ∧
    live town (comes 5 { ninety with days := 91 }) = none ∧ live town (comes 5 { ninety with days := 0, until_ := 95 }) = none := by decide
/-- **Ride.** Ben alone signs: the fare is Cem's at once, and only thing 9 can send it back, only to Ben, before day 3. -/
def fareRow : Row := { owner := 3, what := 0, n := 10, by_ := some 9, only := some 2, per := 1, until_ := 3, bound := true }
def booked : Nat × List Place × List (Place × Asset × Option Cond × Nat) × List Take := (0, [2], [], [⟨2, 2, 10, 3, some fareRow, false⟩])
theorem ride_done : holds (live start [booked, (3, [3], [], [⟨3, 3, 10, 3, none, false⟩])]) [(3, 0, 10), (2, 0, 0)] ∧ live start [booked, (2, [3], [], [⟨3, 3, 10, 3, none, false⟩])] = none ∧
  live start [booked, (2, [2], [], [⟨2, 3, 10, 2, none, false⟩])] = none := by decide
theorem ride_missed : holds (live start [booked, (2, [9], [], [⟨9, 3, 10, 2, none, false⟩])]) [(2, 0, 10), (3, 0, 0)] ∧ live start [booked, (2, [9], [], [⟨9, 3, 10, 9, none, false⟩])] = none := by decide
/-- **Rental.** Ben alone lays his own deposit: only to Ada, bound till day 60. -/
def depositRow : Row := { owner := 2, what := 0, n := 10, by_ := some 9, only := some 1, per := 1, until_ := 60, bound := true }
def moved_in : Nat × List Place × List (Place × Asset × Option Cond × Nat) × List Take := (0, [2], [], [⟨2, 2, 10, 2, some depositRow, false⟩])
theorem rental_life : holds (live start [moved_in, (40, [9], [], [⟨9, 3, 3, 1, none, false⟩, ⟨9, 3, 7, 2, none, false⟩])]) [(1, 0, 103), (2, 0, 7)] ∧
  live start [moved_in, (59, [2], [], [⟨2, 3, 10, 2, none, false⟩])] = none ∧ holds (live start [moved_in, (60, [2], [], [⟨2, 3, 10, 2, none, false⟩])]) [(2, 0, 10)] := by decide
/-- **Shelf and auction** are laid by one signature each, and a new price is laid over the old by the owner alone. -/
def apple (price : Nat) : Row := { owner := 1, what := 1, n := 1, by_ := some 7, pay := 0, least := price, per := 1, until_ := 30 }
theorem new_price : holds (live [plain 1 1 1, plain 2 0 6] [(0, [1], [], [⟨1, 0, 1, 1, some (apple 5), false⟩]), (1, [1], [], [⟨1, 2, 1, 1, some (apple 6), false⟩]),
    (2, [2, 7], [], [⟨7, 3, 1, 2, none, false⟩, ⟨2, 1, 6, 1, none, false⟩])]) [(1, 0, 6), (2, 1, 1)] ∧
  live [plain 1 1 1, plain 2 0 6] [(0, [1], [], [⟨1, 0, 1, 1, some (apple 5), false⟩]), (1, [7], [], [⟨7, 2, 1, 1, some (apple 1), false⟩])] = none := by decide

/-! ## A standing order

A design (Spec 17 §2), which no kernel has yet: what it would do with such a row. It stands in the owner's topic, and is a row and not a program: a program there would speak with the owner's voice, and whoever could change it would
have everything. Anybody may set it off, and it lays what the owner wrote down: once in each period, never two, and nothing is saved up. -/
structure Order where
  row : Cond
  to : Place
  n : Nat
  every : Nat
  from_ : Nat
  until_ : Nat
  /-- The first day of the next period in which nothing was laid yet. -/
  next : Nat
/-- What happens when somebody sets it off on a day: lay now, or no. If there isn't enough, the kernel refuses the whole entry, and `next` stays. -/
def ring (o : Order) (day : Nat) : Option Order :=
  if o.from_ ≤ day ∧ day < o.until_ ∧ o.next ≤ day ∧ 0 < o.every then some { o with next := o.from_ + ((day - o.from_) / o.every + 1) * o.every } else none
theorem ring_next {o o' : Order} {day} (h : ring o day = some o') : o.next ≤ day ∧ day < o'.next ∧ o'.from_ = o.from_ ∧ o'.every = o.every ∧ o'.n = o.n ∧
    o.from_ ≤ day ∧ 0 < o.every ∧ o'.next = o.from_ + ((day - o.from_) / o.every + 1) * o.every := by
  unfold ring at h
  split at h
  · rename_i c
    simp only [Option.some.injEq] at h; subst h
    refine ⟨c.2.2.1, ?_, rfl, rfl, rfl, c.1, c.2.2.2, rfl⟩
    have := Nat.lt_div_mul_add (a := day - o.from_) c.2.2.2
    simp only [Nat.add_mul, Nat.one_mul]; omega
  · simp at h
/-- However often and by whomever it is rung. `days`: when it laid something. -/
inductive Rung : Order → List Nat → Order → Prop
  | none (o) : Rung o [] o
  | step {o ds o1 day o2} : Rung o ds o1 → ring o1 day = some o2 → Rung o (day :: ds) o2
theorem rung_keeps {o ds o'} (h : Rung o ds o') : o'.from_ = o.from_ ∧ o'.every = o.every ∧ o'.n = o.n ∧ ∀ d ∈ ds, d < o'.next := by
  induction h with
  | none => simp
  | step _ r ih =>
    obtain ⟨h1, h2, h3, h4, h5, _⟩ := ring_next r
    refine ⟨h3.trans ih.1, h4.trans ih.2.1, h5.trans ih.2.2.1, fun d hd => ?_⟩
    rcases List.mem_cons.mp hd with e | e
    · subst e; exact h2
    · have := ih.2.2.2 d e; omega
/-- **Never twice in one period,** whoever rings and however often. -/
theorem once_each {o ds o'} (h : Rung o ds o') : (ds.map fun d => (d - o.from_) / o.every).Nodup := by
  induction h with
  | none => simp
  | @step ds1 o1 now o2 h r ih =>
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun m => ?_, ih⟩
    obtain ⟨d, hd, e⟩ := List.mem_map.mp m
    -- what was laid earlier ended before `next`, which starts a period
    cases h with
    | none => simp at hd
    | @step ds0 o0 before _ h' r' =>
      have k := rung_keeps (.step h' r')
      obtain ⟨n1, _, _, _, _, _⟩ := ring_next r
      obtain ⟨_, _, f3, f4, _, f6, f7, f8⟩ := ring_next r'
      have k' := rung_keeps h'
      have dn := k.2.2.2 d hd
      rw [k'.1, k'.2.1] at f8
      rw [k'.1] at f6
      rw [k'.2.1] at f7
      rw [f8] at dn n1
      have q1 : 0 < (before - o.from_) / o.every + 1 := Nat.succ_pos _
      generalize (before - o.from_) / o.every + 1 = q at dn n1 q1
      have a1 : (d - o.from_) / o.every < q := (Nat.div_lt_iff_lt_mul f7).mpr (by
        have : 0 < q * o.every := Nat.mul_pos q1 f7
        omega)
      have a2 : q ≤ (now - o.from_) / o.every := (Nat.le_div_iff_mul_le f7).mpr (by omega)
      omega

/-- **Subscription.** Ada pays thing 9 up to 10 in each 30 days, from day 0 to 90. What was laid for a month is open only in that month. -/
def month : Order := { row := { by_ := some 9, only := some 9, until_ := 0 }, to := 1, n := 10, every := 30, from_ := 0, until_ := 90, next := 0 }
def laidOn (o : Order) (day : Nat) : Option Row := (ring o day).map fun o' => { o.row with owner := o.to, what := 0, n := o.n, until_ := o'.next }
theorem rings : (ring month 3).isSome ∧ ((ring month 3).bind (ring · 20)).isNone ∧ ((ring month 3).bind (ring · 31)).isSome ∧ (ring month 90).isNone := by decide
/-- The rest stays Ada's own free money the whole time, and what the thing didn't fetch in its month is hers alone again. -/
theorem subscription_life :
    let first := (3, [1], [], [⟨1, 0, 10, 1, laidOn month 3, false⟩]); let fetch day row n := (day, [9], [], [⟨9, row, n, 9, none, false⟩])
    holds (live [plain 1 0 25] [first, fetch 5 1 10]) [(1, 0, 15), (9, 0, 10)] ∧ live [plain 1 0 25] [first, fetch 5 1 11] = none ∧
    live [plain 1 0 25] [first, fetch 31 1 10] = none ∧ live [plain 1 0 25] [first, fetch 5 0 10] = none ∧
    live [plain 1 0 9] [first] = none ∧ holds (live [plain 1 0 25] [first, (4, [1], [], [⟨1, 0, 15, 2, none, false⟩])]) [(2, 0, 15), (1, 0, 10)] := by decide

/-! ## Where it ends: a pool

A pool is an owner like any other, so it may give away what is its own. Rows say who has a *share* (asset 5, made by pool 7).
They don't say what a share is worth. That is a law about the pool's program, and it needs a proof. -/
def pool : State := [plain 7 0 1000, plain 1 5 60, plain 2 5 40]
/-- The kernel lets a pool of 1000 go to Cem, while Ada and Ben still have all their shares. -/
theorem a_pool_can_rob : holds (okB 1 pool [7] [] [⟨7, 0, 1000, 3, none, false⟩]) [(3, 0, 1000), (1, 5, 60), (2, 5, 40), (7, 0, 0)] := by decide
/-- *Together or not at all* can't be said by a row either: Ada pledges 10 if 100 come together, and thing 7 takes hers alone. -/
def pledge : State := [{ owner := 1, what := 0, n := 10, by_ := some 7, only := some 3, per := 1, until_ := 9, bound := true }]
theorem taken_alone : (okB 1 pledge [7] [] [⟨7, 0, 10, 3, none, false⟩]).isSome := by decide
/-- *What the signer leaves open is open to the contract:* Ben offers up to 30 for an apple that costs 5, and contract 7 keeps 25. -/
def generous : State := [{ owner := 1, what := 1, n := 10, by_ := some 7, pay := 0, least := 5, per := 1, until_ := 30 },
  { owner := 2, what := 0, n := 30, by_ := some 7, pay := 1, least := 1, per := 30, until_ := 2 }]
theorem keeps_the_rest : holds (okB 1 generous [2, 7] [] [⟨7, 0, 1, 2, none, false⟩, ⟨7, 1, 5, 1, none, false⟩, ⟨7, 1, 25, 7, none, false⟩]) [(7, 0, 25), (1, 0, 5), (2, 1, 1)] := by decide
end Rows
