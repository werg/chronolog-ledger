import ChronologLedger.Accounting
import ChronologLedger.Capabilities

/-!
# Accounts: balances beside objects (`accounts.ts`)

The table `accounts` maps a principal and a fungible resource to a balance; an account exists while
it holds something. A withdrawal takes from it, an output with identity `account` pays into it. All
withdrawals come before any payment, so none can spend what its own transition pays in.
-/

namespace ChronologLedger

abbrev Accounts := List (AccountKey × U256)

/-- What an account holds; one without a row holds nothing. -/
def balanceOf (a : Accounts) (k : AccountKey) : Nat := ((look a k).map (·.val)).getD 0

/-- Write a balance. An empty account keeps no row. -/
def setBalance (a : Accounts) (k : AccountKey) (n : U256) : Accounts :=
  if n.val = 0 then a.filter (·.1 ≠ k) else put a k n

def maxWithdrawals : Nat := 32

/-! ## Stage 1: shapes -/

def ProposedObject.isPayment (o : ProposedObject) : Bool := o.identity = .account
/-- The datum of what has none: CBOR null. -/
def noDatum : ByteArray := ⟨#[0xf6]⟩

/-- A payment carries amounts to a principal, and nothing else. -/
def paymentShape (o : ProposedObject) : Prop :=
  (match o.ownership with | .ownedByPrincipal _ => True | _ => False) ∧ o.capability = none ∧ o.datum = noDatum ∧
  o.resources ≠ [] ∧ ∀ e ∈ o.resources, match e.holding with | .amount _ => True | .units _ => False
instance (o : ProposedObject) : Decidable (paymentShape o) := by
  unfold paymentShape
  have : ∀ e : ResourceEntry, Decidable (match e.holding with | .amount _ => True | .units _ => False) := by
    intro e; split <;> infer_instance
  have : Decidable (match o.ownership with | .ownedByPrincipal _ => True | _ => False) := by split <;> infer_instance
  infer_instance

/-- Withdrawals are sorted by principal and resource, one for each account. -/
def checkAccountShapes (b : IntentBody) : Result Unit := do
  let code := "account:malformed"
  require ((∀ w ∈ b.withdrawals, 0 < w.amount.val) ∧ sortedIds (b.withdrawals.map fun w => w.principalId ++ w.resourceId)) code
  require (∀ o ∈ b.proposedOutputs, o.isPayment = true → paymentShape o) code

/-! ## Stage 4: balances -/

def withdraw (a : Accounts) (w : Withdrawal) : Result Accounts :=
  if h : w.amount.val ≤ balanceOf a w.account then
    .ok (setBalance a w.account ⟨balanceOf a w.account - w.amount.val, by
      have : balanceOf a w.account < 2^256 := by
        unfold balanceOf; cases look a w.account <;> simp
      omega⟩)
  else .error "account:insufficient"

def payIn (a : Accounts) (p : AccountKey × U256) : Result Accounts :=
  match checkedU256 (balanceOf a p.1 + p.2.val) with
  | some n => .ok (setBalance a p.1 n)
  | none => .error "conservation:u256_overflow"

/-- What one output pays into accounts. -/
def ProposedObject.credits (o : ProposedObject) : List (AccountKey × U256) :=
  match o.isPayment, o.ownership with
  | true, .ownedByPrincipal p => o.resources.filterMap fun e => match e.holding with
    | .amount n => some ((p, e.resourceId), n)
    | .units _ => none
  | _, _ => []

/-- The accounts a transition touches: first each withdrawal's, in order, then the others in the order
    outputs first pay into them. -/
def touchedAccounts (b : IntentBody) : List AccountKey :=
  (b.withdrawals.map (·.account) ++ (b.proposedOutputs.flatMap (·.credits)).map Prod.fst).eraseDups
def maxAccounts : Nat := 64

/-- The balances a transition leaves: withdrawals first, then payments. -/
def settleAccounts (a : Accounts) (b : IntentBody) : Result Accounts := do
  let drawn ← steps withdraw a b.withdrawals
  steps payIn drawn (b.proposedOutputs.flatMap (·.credits))

/-! ## What stage 4 does to balances -/

/-- What a list of withdrawals takes from an account. -/
def withdrawnFrom (ws : List Withdrawal) (k : AccountKey) : Nat :=
  (ws.map fun w => if w.account = k then w.amount.val else 0).sum
/-- What a list of payments puts into an account. -/
def paidInto (ps : List (AccountKey × U256)) (k : AccountKey) : Nat :=
  (ps.map fun p => if p.1 = k then p.2.val else 0).sum

theorem look_filter {κ α : Type} [DecidableEq κ] (t : List (κ × α)) (k j : κ) :
    look (t.filter (·.1 ≠ k)) j = if k = j then none else look t j := by
  by_cases h : k = j
  · subst h
    simp only [look, ↓reduceIte, Option.map_eq_none_iff, List.find?_eq_none, List.mem_filter]
    rintro x ⟨_, hx⟩
    simpa using hx
  · simp only [look, ite_eq_right h]
    congr 1
    rw [List.find?_filter]
    refine find_congr fun x _ => ?_
    by_cases hx : x.1 = j
    · simp [hx, Ne.symm h]
    · simp [hx]

theorem balance_set (a : Accounts) (k j : AccountKey) (n : U256) :
    balanceOf (setBalance a k n) j = if k = j then n.val else balanceOf a j := by
  unfold setBalance
  by_cases zero : n.val = 0
  · rw [ite_eq_left zero]
    simp only [balanceOf, look_filter]
    split
    · simp [zero]
    · rfl
  · rw [ite_eq_right zero]
    simp only [balanceOf, look_put]
    split <;> rfl

theorem withdraw_ok {a z : Accounts} {w : Withdrawal} (h : withdraw a w = .ok z) :
    w.amount.val ≤ balanceOf a w.account ∧ ∃ n : U256, n.val + w.amount.val = balanceOf a w.account ∧ z = setBalance a w.account n := by
  unfold withdraw at h
  split at h
  · rename_i le
    simp only [Except.ok.injEq] at h
    exact ⟨le, _, by simp only; omega, h.symm⟩
  · simp at h

theorem payIn_ok {a z : Accounts} {p : AccountKey × U256} (h : payIn a p = .ok z) :
    ∃ n : U256, n.val = balanceOf a p.1 + p.2.val ∧ z = setBalance a p.1 n := by
  unfold payIn at h
  split at h
  · rename_i n hn
    simp only [Except.ok.injEq] at h
    unfold checkedU256 at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      exact ⟨n, by rw [← hn], h.symm⟩
    · simp at hn
  · simp at h

/-- After the withdrawals an account holds that much less, and it held that much. -/
theorem withdraws_ok : ∀ {ws : List Withdrawal} {a z : Accounts}, steps withdraw a ws = .ok z →
    ∀ k, balanceOf z k + withdrawnFrom ws k = balanceOf a k
  | [], a, z, h, k => by simp only [steps, Except.ok.injEq] at h; subst h; simp [withdrawnFrom]
  | w :: ws, a, z, h, k => by
    simp only [steps, bind_ok] at h
    obtain ⟨m, hm, rest⟩ := h
    obtain ⟨_, n, hn, rfl⟩ := withdraw_ok hm
    have ih := withdraws_ok rest k
    rw [balance_set] at ih
    simp only [withdrawnFrom, List.map_cons, List.sum_cons] at ih ⊢
    split at ih
    · rename_i e; subst e; simp only [↓reduceIte]; omega
    · rename_i e; rw [ite_eq_right e]; omega

theorem payIns_ok : ∀ {ps : List (AccountKey × U256)} {a z : Accounts}, steps payIn a ps = .ok z →
    ∀ k, balanceOf z k = balanceOf a k + paidInto ps k
  | [], a, z, h, k => by simp only [steps, Except.ok.injEq] at h; subst h; simp [paidInto]
  | p :: ps, a, z, h, k => by
    simp only [steps, bind_ok] at h
    obtain ⟨m, hm, rest⟩ := h
    obtain ⟨n, hn, rfl⟩ := payIn_ok hm
    have ih := payIns_ok rest k
    rw [balance_set] at ih
    simp only [paidInto, List.map_cons, List.sum_cons] at ih ⊢
    split at ih
    · rename_i e; subst e; simp only [↓reduceIte]; omega
    · rename_i e; rw [ite_eq_right e]; omega

/-- Every balance after stage 4: before, less what was withdrawn, plus what was paid in; and what
    was withdrawn was there before anything was paid in. -/
theorem settleAccounts_ok {a z : Accounts} {b : IntentBody} (h : settleAccounts a b = .ok z) (k : AccountKey) :
    withdrawnFrom b.withdrawals k ≤ balanceOf a k ∧
    balanceOf z k + withdrawnFrom b.withdrawals k = balanceOf a k + paidInto (b.proposedOutputs.flatMap (·.credits)) k := by
  simp only [settleAccounts, bind_ok] at h
  obtain ⟨m, hm, h⟩ := h
  have one := withdraws_ok hm k
  have two := payIns_ok h k
  omega

theorem withdrawnFrom_mem {ws : List Withdrawal} {w : Withdrawal} (h : w ∈ ws) :
    w.amount.val ≤ withdrawnFrom ws w.account := by
  induction ws with
  | nil => cases h
  | cons x xs ih =>
    simp only [withdrawnFrom, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h; omega

theorem withdrawnFrom_pos {ws : List Withdrawal} {k : AccountKey} (h : 0 < withdrawnFrom ws k) :
    ∃ w ∈ ws, w.account = k := by
  induction ws with
  | nil => simp [withdrawnFrom] at h
  | cons x xs ih =>
    by_cases e : x.account = k
    · exact ⟨x, List.mem_cons_self, e⟩
    · simp only [withdrawnFrom, List.map_cons, List.sum_cons, ite_eq_right e, Nat.zero_add] at ih h
      obtain ⟨w, hw, e⟩ := ih h
      exact ⟨w, List.mem_cons_of_mem _ hw, e⟩

theorem withdrawals_nodup {b : IntentBody} (h : checkAccountShapes b = .ok ()) : (b.withdrawals.map (·.account)).Nodup := by
  simp only [checkAccountShapes, bind_ok, require_ok] at h
  obtain ⟨_, ⟨_, sorted⟩, _⟩ := h
  have := sortedIds_nodup sorted
  rw [List.Nodup, List.pairwise_map] at this ⊢
  exact this.imp fun ne e => ne (by have := Prod.mk.inj e; rw [this.1, this.2])

/-- With one withdrawal for each account, what an account loses is the amount of its withdrawal. -/
theorem withdrawnFrom_one : ∀ {ws : List Withdrawal}, (ws.map (·.account)).Nodup → ∀ {w}, w ∈ ws →
    withdrawnFrom ws w.account = w.amount.val
  | [], _, _, h => by cases h
  | x :: xs, nodup, w, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at nodup
    simp only [withdrawnFrom, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · have : (xs.map fun y => if y.account = w.account then y.amount.val else 0).sum = 0 := by
        rcases Nat.eq_zero_or_pos (withdrawnFrom xs w.account) with z | p
        · exact z
        · obtain ⟨y, hy, e⟩ := withdrawnFrom_pos p
          exact absurd e (nodup.1 y hy)
      simp [this]
    · rw [ite_eq_right fun e => nodup.1 w h e.symm, Nat.zero_add]
      exact withdrawnFrom_one nodup.2 h

/-! ## Accounts as entries of the balance sheet -/

/-- What accounts hold, as entries beside those of objects. -/
def accountEntries (a : Accounts) : List ResourceEntry := a.map fun x => ⟨x.1.2, .amount x.2⟩

theorem accounts_no_units (a : Accounts) (r : ResourceId) : unitsOf r (accountEntries a) = [] := by
  simp only [unitsOf, accountEntries, List.flatMap_eq_nil_iff, List.mem_map]
  rintro e ⟨x, _, rfl⟩
  simp [ResourceEntry.unitIds]

/-- One row for each account, and none that is empty. -/
def Tidy (a : Accounts) : Prop := (a.map Prod.fst).Nodup ∧ ∀ x ∈ a, 0 < x.2.val

private theorem amount_cons (r : ResourceId) (x : AccountKey × U256) (a : Accounts) :
    amountOf r (accountEntries (x :: a)) = (if x.1.2 = r then x.2.val else 0) + amountOf r (accountEntries a) := by
  simp [amountOf, accountEntries]

private theorem balance_cons (x : AccountKey × U256) (a : Accounts) (k : AccountKey) :
    balanceOf (x :: a) k = if x.1 = k then x.2.val else balanceOf a k := by
  by_cases h : x.1 = k <;> simp [balanceOf, look, h]

private theorem balance_absent {a : Accounts} {k : AccountKey} (h : k ∉ a.map Prod.fst) : balanceOf a k = 0 := by
  have : look a k = none := by
    simp only [look, Option.map_eq_none_iff, List.find?_eq_none]
    intro x hx e
    exact h (List.mem_map.mpr ⟨x, hx, by simpa using e⟩)
  simp [balanceOf, this]

private theorem amount_filter (r : ResourceId) (k : AccountKey) : ∀ {a : Accounts}, (a.map Prod.fst).Nodup →
    amountOf r (accountEntries (a.filter (·.1 ≠ k))) + (if k.2 = r then balanceOf a k else 0) = amountOf r (accountEntries a)
  | [], _ => by simp [accountEntries, amountOf, balanceOf, look]
  | x :: a, nodup => by
    simp only [List.map_cons, List.nodup_cons] at nodup
    have ih := amount_filter r k nodup.2
    rw [amount_cons, balance_cons]
    by_cases h : x.1 = k
    · rw [List.filter_cons_of_neg (by simpa using h), ite_eq_left h]
      rw [balance_absent (h ▸ nodup.1)] at ih
      simp only [ite_self, Nat.add_zero] at ih
      rw [ih, h]
      omega
    · rw [List.filter_cons_of_pos (by simpa using h), amount_cons, ite_eq_right h]
      omega

theorem setBalance_tidy {a : Accounts} (tidy : Tidy a) (k : AccountKey) (n : U256) : Tidy (setBalance a k n) := by
  have rest : Tidy (a.filter (·.1 ≠ k)) :=
    ⟨(List.filter_sublist.map _).nodup tidy.1, fun x hx => tidy.2 x (List.mem_filter.mp hx).1⟩
  unfold setBalance
  split
  · exact rest
  · rename_i pos
    refine ⟨?_, ?_⟩
    · simp only [put, List.map_cons, List.nodup_cons]
      refine ⟨?_, rest.1⟩
      simp only [List.mem_map, List.mem_filter, not_exists, not_and]
      rintro x ⟨_, hx⟩ e
      simp [e] at hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.pos_of_ne_zero pos
      · exact rest.2 x hx

/-- Writing one balance moves the total of its resource by the difference, and no other total. -/
theorem setBalance_amount {a : Accounts} (tidy : Tidy a) (k : AccountKey) (n : U256) (r : ResourceId) :
    amountOf r (accountEntries (setBalance a k n)) + (if k.2 = r then balanceOf a k else 0) =
      amountOf r (accountEntries a) + (if k.2 = r then n.val else 0) := by
  have cut := amount_filter r k tidy.1
  unfold setBalance
  split
  · rename_i zero
    rw [zero]
    simp only [ite_self, Nat.add_zero]
    exact cut
  · rw [put, amount_cons]
    dsimp only
    omega

/-- What a list of payments puts into accounts, as entries. -/
def creditEntries (ps : List (AccountKey × U256)) : List ResourceEntry := ps.map fun p => ⟨p.1.2, .amount p.2⟩

private theorem amount_one (r : ResourceId) (e : ResourceEntry) (es : List ResourceEntry) :
    amountOf r (e :: es) = amountOf r [e] + amountOf r es := amountOf_append r [e] es
private theorem amount_single (r x : ResourceId) (n : U256) : amountOf r [⟨x, .amount n⟩] = if x = r then n.val else 0 := by
  simp [amountOf]

theorem withdraws_amount (r : ResourceId) : ∀ {ws : List Withdrawal} {a z : Accounts}, Tidy a → steps withdraw a ws = .ok z →
    Tidy z ∧ amountOf r (accountEntries z) + amountOf r (ws.map (·.entry)) = amountOf r (accountEntries a)
  | [], a, z, tidy, h => by simp only [steps, Except.ok.injEq] at h; subst h; exact ⟨tidy, by simp [amountOf]⟩
  | w :: ws, a, z, tidy, h => by
    simp only [steps, bind_ok] at h
    obtain ⟨m, hm, rest⟩ := h
    obtain ⟨_, n, hn, rfl⟩ := withdraw_ok hm
    have moved := setBalance_amount tidy w.account n r
    obtain ⟨t, ih⟩ := withdraws_amount r (setBalance_tidy tidy w.account n) rest
    refine ⟨t, ?_⟩
    rw [List.map_cons, amount_one, Withdrawal.entry, amount_single]
    have same : w.account.2 = w.resourceId := rfl
    rw [same] at moved
    by_cases e : w.resourceId = r
    · rw [ite_eq_left e, ite_eq_left e] at moved; rw [ite_eq_left e]; omega
    · rw [ite_eq_right e, ite_eq_right e] at moved; rw [ite_eq_right e]; omega

theorem payIns_amount (r : ResourceId) : ∀ {ps : List (AccountKey × U256)} {a z : Accounts}, Tidy a → steps payIn a ps = .ok z →
    Tidy z ∧ amountOf r (accountEntries z) = amountOf r (accountEntries a) + amountOf r (creditEntries ps)
  | [], a, z, tidy, h => by simp only [steps, Except.ok.injEq] at h; subst h; exact ⟨tidy, by simp [amountOf, creditEntries]⟩
  | p :: ps, a, z, tidy, h => by
    simp only [steps, bind_ok] at h
    obtain ⟨m, hm, rest⟩ := h
    obtain ⟨n, hn, rfl⟩ := payIn_ok hm
    have moved := setBalance_amount tidy p.1 n r
    obtain ⟨t, ih⟩ := payIns_amount r (setBalance_tidy tidy p.1 n) rest
    refine ⟨t, ?_⟩
    rw [creditEntries, List.map_cons, amount_one, amount_single, ← creditEntries]
    by_cases e : p.1.2 = r
    · rw [ite_eq_left e, ite_eq_left e] at moved; rw [ite_eq_left e]; omega
    · rw [ite_eq_right e, ite_eq_right e] at moved; rw [ite_eq_right e]; omega

/-- Accounts lose what is withdrawn and gain what is paid in, resource by resource. -/
theorem settleAccounts_amount {a z : Accounts} {b : IntentBody} (tidy : Tidy a) (h : settleAccounts a b = .ok z) (r : ResourceId) :
    Tidy z ∧ amountOf r (accountEntries z) + amountOf r (b.withdrawals.map (·.entry)) =
      amountOf r (accountEntries a) + amountOf r (creditEntries (b.proposedOutputs.flatMap (·.credits))) := by
  simp only [settleAccounts, bind_ok] at h
  obtain ⟨m, hm, h⟩ := h
  obtain ⟨t, one⟩ := withdraws_amount r tidy hm
  obtain ⟨t', two⟩ := payIns_amount r t h
  exact ⟨t', by omega⟩

/-- A well-formed payment's credits are its resources. -/
theorem credits_of_payment {o : ProposedObject} (pays : o.isPayment = true) (shape : paymentShape o) :
    creditEntries o.credits = o.resources := by
  obtain ⟨owner, _, _, _, amounts⟩ := shape
  unfold ProposedObject.credits
  rw [pays]
  cases ho : o.ownership with
  | ownedByPrincipal p =>
    simp only
    have : ∀ es : List ResourceEntry, (∀ e ∈ es, match e.holding with | .amount _ => True | .units _ => False) →
        creditEntries (es.filterMap fun e => match e.holding with
          | .amount n => some ((p, e.resourceId), n)
          | .units _ => none) = es := by
      intro es
      induction es with
      | nil => intro _; rfl
      | cons e es ih =>
        intro all
        have here := all e List.mem_cons_self
        have rest := ih fun x hx => all x (List.mem_cons_of_mem _ hx)
        obtain ⟨id, holding⟩ := e
        cases holding with
        | amount n => exact congrArg (⟨id, .amount n⟩ :: ·) rest
        | units us => exact here.elim
    exact this _ amounts
  | _ => rw [ho] at owner; exact owner.elim

theorem no_credits {o : ProposedObject} (h : o.isPayment = false) : o.credits = [] := by
  unfold ProposedObject.credits
  rw [h]

/-- The outputs' resources are those that stay in objects and those paid into accounts. -/
theorem outputs_split {os : List ProposedObject} (shapes : ∀ o ∈ os, o.isPayment = true → paymentShape o) (r : ResourceId) :
    amountOf r (os.flatMap (·.resources)) =
      amountOf r ((os.filter (!·.isPayment)).flatMap (·.resources)) + amountOf r (creditEntries (os.flatMap (·.credits))) ∧
    unitsOf r (os.flatMap (·.resources)) = unitsOf r ((os.filter (!·.isPayment)).flatMap (·.resources)) := by
  induction os with
  | nil => simp [amountOf, creditEntries]
  | cons o os ih =>
    obtain ⟨amounts, units⟩ := ih fun x hx => shapes x (List.mem_cons_of_mem _ hx)
    have join : creditEntries (o.credits ++ os.flatMap (·.credits)) = creditEntries o.credits ++ creditEntries (os.flatMap (·.credits)) := by
      simp [creditEntries]
    rw [List.flatMap_cons, List.flatMap_cons, amountOf_append, unitsOf_append, join, amountOf_append]
    cases h : o.isPayment with
    | false =>
      rw [List.filter_cons_of_pos (by simp [h]), List.flatMap_cons, amountOf_append, unitsOf_append, no_credits h, units]
      simp only [creditEntries, List.map_nil] at amounts ⊢
      refine ⟨?_, trivial⟩
      rw [amounts]
      simp [amountOf]
      omega
    | true =>
      have shape := shapes o List.mem_cons_self h
      rw [List.filter_cons_of_neg (by simp [h]), credits_of_payment h shape, units]
      refine ⟨by rw [amounts]; omega, ?_⟩
      have : unitsOf r o.resources = [] := by
        simp only [unitsOf, List.flatMap_eq_nil_iff]
        intro e he
        have := shape.2.2.2.2 e he
        cases hh : e.holding with
        | amount n => simp [ResourceEntry.unitIds, hh]
        | units us => rw [hh] at this; exact this.elim
      rw [this, List.nil_append]

end ChronologLedger
