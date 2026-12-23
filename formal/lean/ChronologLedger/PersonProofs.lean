import ChronologLedger.OfferProofs
import ChronologLedger.Person

/-!
# What a person's account guarantees

For every accepted transition, whatever else it does (`person_acts`): in the account's name only a
device acts, and the account object itself only ever goes on under the same guard, in one of six ways.

What follows for its owner (`person_stays`): nobody loses a device to someone who has only stolen
another. The account keeps every device unless a device and the people chosen for recovery agree, or a
change has waited its time; and a change that comes to be under way is not ready before that wait.
-/

namespace ChronologLedger

open CRL Build Bridge Kit TreasuryProgram

/-! ## The terms -/

structure PersonRules where
  devices : List PrincipalId
  members : List Member
  threshold : Nat
  waitMs : Nat
def PersonRules.Is (r : PersonRules) (x : Val) : Prop := FieldIs x "devices" (fun y => y = byteStrings r.devices) ∧ FieldIs x "members" (MembersAre r.members) ∧
  FieldIs x "threshold" (NatIs r.threshold) ∧ FieldIs x "waitMs" (NatIs r.waitMs)

/-- A change under way: these rules can take over from `readyAtMs`. -/
structure Pending where
  readyAtMs : Nat
  rules : PersonRules
def Pending.Is (p : Pending) (x : Val) : Prop := FieldIs x "readyAtMs" (NatIs p.readyAtMs) ∧ FieldIs x "rules" p.rules.Is

structure Person where
  rules : PersonRules
  pending : Option Pending
def Person.Is (v : Person) (x : Val) : Prop := FieldIs x "rules" v.rules.Is ∧ FieldIs x "pending" (OptIs Pending.Is v.pending)

theorem PersonRules.read {d : Nat} {x : Val} (h : conformsAt (d+4) personRulesTy x = true) : ∃ r : PersonRules, r.Is x := by
  obtain ⟨ds, h0⟩ := read_field h (name := "devices") (t := .vec .bytes32 16) (P := fun (ds : List Digest32) y => y = byteStrings ds) (by simp) read_units
  obtain ⟨ms, h1⟩ := read_field h (name := "members") (t := membersTy) (P := MembersAre) (by simp) read_members
  obtain ⟨n, h2⟩ := read_field h (name := "threshold") (t := .u64) (by simp) read_nat
  obtain ⟨w, h3⟩ := read_field h (name := "waitMs") (t := .u64) (by simp) read_nat
  exact ⟨⟨ds, ms, n, w⟩, h0, h1, h2, h3⟩
theorem Pending.read {d : Nat} {x : Val} (h : conformsAt (d+5) pendingTy x = true) : ∃ p : Pending, p.Is x := by
  obtain ⟨n, h0⟩ := read_field h (name := "readyAtMs") (t := .u64) (by simp) read_nat
  obtain ⟨r, h1⟩ := read_field h (name := "rules") (t := personRulesTy) (by simp) PersonRules.read
  exact ⟨⟨n, r⟩, h0, h1⟩
theorem Person.read {d : Nat} {x : Val} (h : conformsAt (d+7) personDatumTy x = true) : ∃ v : Person, v.Is x := by
  obtain ⟨p, h0⟩ := read_field h (name := "pending") (t := .option pendingTy) (by simp) (read_opt Pending.read)
  obtain ⟨r, h1⟩ := read_field h (name := "rules") (t := personRulesTy) (by simp) (PersonRules.read (d := d+2))
  exact ⟨⟨r, p⟩, h1, h0⟩

theorem agrees_units : Agrees fun (us : List Digest32) (x : Val) => x = byteStrings us := by
  rintro d as bs x y e rfl hb
  match d with
  | 0 => simp [valEq] at e
  | 1 => cases as <;> cases bs <;> simp_all [valEq, byteStrings]
  | d+2 => exact ((List.map_inj_right (f := CborVal.bytes) (fun a b e => by simpa using e)).mp (CborVal.array.inj ((valEq_byteStrings e).symm.trans hb)))
theorem agrees_member : Agrees Member.Is := by
  intro d a b x y e ha hb
  have h1 := agrees_field agrees_bytes e ha.1 hb.1
  have h2 := agrees_field agrees_nat e ha.2 hb.2
  cases a; cases b; simp_all
theorem agrees_members : Agrees MembersAre := by
  rintro d as bs _ _ e ⟨xs, rfl, ha⟩ ⟨ys, rfl, hb⟩
  cases d with
  | zero => simp [valEq] at e
  | succ d =>
    simp only [valEq, Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨len, each⟩ := e
    induction as generalizing bs xs ys with
    | nil => cases xs with
      | nil => cases ys with
        | nil => cases bs with
          | nil => rfl
          | cons => exact hb.elim
        | cons => simp at len
      | cons => exact ha.elim
    | cons a as ih => cases xs with
      | nil => exact ha.elim
      | cons x xs => cases ys with
        | nil => simp at len
        | cons y ys => cases bs with
          | nil => exact hb.elim
          | cons b bs =>
            simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at each
            rw [agrees_member each.1 ha.1 hb.1, ih _ ha.2 _ hb.2 (by simpa using len) each.2]
theorem agrees_rules : Agrees PersonRules.Is := by
  intro d a b x y e ha hb
  have h0 := agrees_field agrees_units e ha.1 hb.1
  have h1 := agrees_field agrees_members e ha.2.1 hb.2.1
  have h2 := agrees_field agrees_nat e ha.2.2.1 hb.2.2.1
  have h3 := agrees_field agrees_nat e ha.2.2.2 hb.2.2.2
  cases a; cases b; simp_all
theorem agrees_pending : Agrees Pending.Is := by
  intro d a b x y e ha hb
  have h0 := agrees_field agrees_nat e ha.1 hb.1
  have h1 := agrees_field agrees_rules e ha.2 hb.2
  cases a; cases b; simp_all
theorem agrees_person : Agrees Person.Is := by
  intro d a b x y e ha hb
  have h0 := agrees_field agrees_rules e ha.1 hb.1
  have h1 := agrees_field (agrees_opt agrees_pending) e ha.2 hb.2
  cases a; cases b; simp_all

theorem once_units : Once fun (us : List Digest32) (x : Val) => x = byteStrings us := by
  rintro as bs x rfl hb
  exact (List.map_inj_right (f := CborVal.bytes) (fun a b e => by simpa using e)).mp (CborVal.array.inj hb)
theorem once_member : Once Member.Is := by
  intro a b x ha hb
  have h1 := once_field once_bytes ha.1 hb.1
  have h2 := once_field once_nat ha.2 hb.2
  cases a; cases b; simp_all
theorem once_members : Once MembersAre := by
  rintro as bs _ ⟨xs, rfl, ha⟩ ⟨ys, e, hb⟩
  cases e
  induction as generalizing bs xs with
  | nil => cases xs with
    | nil => cases bs with
      | nil => rfl
      | cons => exact hb.elim
    | cons => exact ha.elim
  | cons a as ih => cases xs with
    | nil => exact ha.elim
    | cons x xs => cases bs with
      | nil => exact hb.elim
      | cons b bs => rw [once_member ha.1 hb.1, ih _ ha.2 hb.2]
theorem once_rules : Once PersonRules.Is := by
  intro a b x ha hb
  have h0 := once_field once_units ha.1 hb.1
  have h1 := once_field once_members ha.2.1 hb.2.1
  have h2 := once_field once_nat ha.2.2.1 hb.2.2.1
  have h3 := once_field once_nat ha.2.2.2 hb.2.2.2
  cases a; cases b; simp_all
theorem once_pending : Once Pending.Is := by
  intro a b x ha hb
  have h0 := once_field once_nat ha.1 hb.1
  have h1 := once_field once_rules ha.2 hb.2
  cases a; cases b; simp_all
theorem once_person : Once Person.Is := by
  intro a b x ha hb
  have h0 := once_field once_rules ha.1 hb.1
  have h1 := once_field (once_opt once_pending) ha.2 hb.2
  cases a; cases b; simp_all

namespace PersonProgram

/-- One of the devices signed the transition or approved its plan. -/
def Device (t : CheckedTx) (v : Person) : Prop := ∃ w ∈ v.rules.devices, Agreed t w
/-- So did enough of the people chosen for recovery. -/
def Chosen (t : CheckedTx) (v : Person) : Prop := Enough (Agreed t) v.rules.members v.rules.threshold

/-- An output is the account's next version: under the same program, holding a capability if the account
    did, and all it held unless `spends`, with terms `is` holds for. -/
def Goes (t : CheckedTx) (i : Nat) (own : VersionedObject) (spends : Prop) (is : Person → Prop) : Prop :=
  ∃ p ∈ t.loaded.outputs.zip t.body.proposedOutputs, p.2.identity = .successor i ∧ p.1.ownership.program = own.ownership.program ∧
    (spends ∨ p.1.resources.map shown = own.resources.map shown) ∧ p.1.capability.isSome = own.capability.isSome ∧
    ∃ d v, decodeLedgerCbor p.1.datum = .ok d ∧ Person.Is v d ∧ is v

/-- The six things that can happen to the account object. -/
def Moves (t : CheckedTx) (i : Nat) (own : VersionedObject) (v : Person) : Prop :=
  -- Use: a device; the terms stay as they are
  (Device t v ∧ Goes t i own True (· = v)) ∨
  -- Add: a device; every device stays, and so does all else
  (Device t v ∧ Goes t i own False fun n => n.pending = v.pending ∧ n.rules.members = v.rules.members ∧ n.rules.threshold = v.rules.threshold ∧
    n.rules.waitMs = v.rules.waitMs ∧ ∀ w ∈ v.rules.devices, w ∈ n.rules.devices) ∨
  -- Propose: a device, or the people chosen; ready no sooner than the wait allows, and someone has a device then
  ((Device t v ∨ Chosen t v) ∧ Goes t i own False fun n => n.rules = v.rules ∧
    ∃ p, n.pending = some p ∧ p.rules.devices ≠ [] ∧ t.effectiveTimeMs + v.rules.waitMs ≤ p.readyAtMs) ∨
  -- Stop: a device, or the people chosen
  ((Device t v ∨ Chosen t v) ∧ Goes t i own False fun n => n.rules = v.rules ∧ n.pending = none) ∨
  -- Change: a device and the people chosen; anything, as long as someone has a device
  (Device t v ∧ Chosen t v ∧ Goes t i own False fun n => n.pending = none ∧ n.rules.devices ≠ []) ∨
  -- Finish: anyone, once the change under way has waited; it takes over as it was proposed
  (∃ p, v.pending = some p ∧ p.readyAtMs ≤ t.effectiveTimeMs ∧ Goes t i own False fun n => n.pending = none ∧ n.rules = p.rules)

/-- At most one output goes on from an input. -/
def OneNext (t : CheckedTx) : Prop := ∀ i, ∀ p ∈ t.loaded.outputs.zip t.body.proposedOutputs, ∀ q ∈ t.loaded.outputs.zip t.body.proposedOutputs,
  p.2.identity = .successor i → q.2.identity = .successor i → p = q

theorem Goes.and {t : CheckedTx} {i : Nat} {own : VersionedObject} {S : Prop} {P Q : Person → Prop} (one : OneNext t) (h : Goes t i own S P) (h' : Goes t i own S Q) :
    Goes t i own S fun n => P n ∧ Q n := by
  obtain ⟨p, mem, next, prog, holds, cap, d, v, dec, is, hp⟩ := h
  obtain ⟨p', mem', next', _, _, _, d', v', dec', is', hq⟩ := h'
  cases one i p mem p' mem' next next'
  cases dec.symm.trans dec'
  cases once_person is is'
  exact ⟨p, mem, next, prog, holds, cap, d, v, dec, is, hp, hq⟩

theorem Goes.mono {t : CheckedTx} {i : Nat} {own : VersionedObject} {S S' : Prop} {P Q : Person → Prop} (h : Goes t i own S P) (imp : ∀ n, P n → Q n) (s : S → S') :
    Goes t i own S' Q := by
  obtain ⟨p, mem, next, prog, holds, cap, d, v, dec, is, hp⟩ := h
  exact ⟨p, mem, next, prog, holds.imp_left s, cap, d, v, dec, is, imp v hp⟩

section rules
variable {ctx : TransitionContext} {red : Ty} {Δ : Scope} {a b d it : Term} {dv w : Val} {t : CheckedTx} {place : PredicateTarget} {ref : Digest32} {v : Person}
  {i : Nat} {own : VersionedObject}

theorem holds_goes (s : Sees t place ref ctx) (hown : t.loaded.inputs[i]? = some own) (small : ∀ e ∈ own.resources, e.quantity < 2 ^ 256)
    (smallOut : ∀ p ∈ t.loaded.outputs.zip t.body.proposedOutputs, ∀ e ∈ p.1.resources, e.quantity < 2 ^ 256) (hi : Is ctx red Δ it .u64 (.uint i))
    {test : Term → Term} {spends : Term} {S : Prop} {P : Person → Prop} (hs : ∀ Δ', CRL.Holds ctx red Δ' spends → S)
    (tests : ∀ (n : Person) (y : Val) (o q m : Ty × Val), n.Is y → CRL.Holds ctx red ((personDatumTy, y) :: o :: q :: m :: Δ) (test (bound (Δ.length + 3))) → P n)
    (h : CRL.Holds ctx red Δ (goesOn it test spends)) : Goes t i own S P := by
  obtain ⟨y, e, h⟩ := holds_has (is_at is_inputs hi) h
  rw [s.inputs, List.getElem?_map, hown] at e
  cases e
  have inX := is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (objectTy, objectView own))
  obtain ⟨y, hy, p, h⟩ := holds_any is_outputs h
  rw [s.outputs] at hy
  obtain ⟨⟨o, q⟩, mem, rfl⟩ := List.mem_map.mp hy
  have inO := is_bound (ctx := ctx) (red := red) (Δ := p :: (objectTy, objectView own) :: Δ) (p := (outputTy, outputView o q))
  obtain ⟨next, guard, holds, cap, terms⟩ := holds_all h
  refine ⟨(o, q), mem, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨k, name, σ, x, arm, e, hk, harm, run⟩ := gives_cases okNe (is_get (i := 4) inO rfl (v := identityView q.identity) (by shows)) next
    match k, hk, harm with
    | 0, _, harm => cases harm; exact (no_holds run).elim
    | k+2, hk, _ => simp at hk
    | 1, hk, harm =>
      cases hk
      cases harm
      cases hq : q.identity with
      | successor j =>
        rw [hq] at e
        obtain ⟨_, rfl⟩ := variantVal_inj e
        rw [holds_eq_uint is_bound (hi.inside [_, _, _, _]) run]
      | _ => rw [hq] at e; simp [identityView, variantVal] at e
  · exact same_program (n := 30) (holds_eq (is_get (i := 6) inO rfl (v := ownershipView o.ownership) (by shows))
      (is_get (i := 4) inX.push2 rfl (v := ownershipView own.ownership) (by shows)) guard)
  · rcases holds_or2 holds with h | h
    · exact .inl (hs _ h)
    · exact .inr (same_entries (n := 29) (smallOut (o, q) mem) small
        (holds_eq (is_get (i := 7) (v := .array (o.resources.map entryView)) inO rfl (by shows)) (is_get (i := 6) (v := .array (own.resources.map entryView)) inX.push2 rfl (by shows)) h))
  · have := holds_eq (is_get (i := 3) (v := .bool o.capability.isSome) inO rfl (by shows)) (is_get (i := 2) (v := .bool own.capability.isSome) inX.push2 rfl (by shows)) cap
    simpa [valEq] using this
  · obtain ⟨y, dec, ok, h⟩ := holds_decode (is_get (i := 1) (v := .bytes o.datum) inO rfl (by shows)) terms
    obtain ⟨n, is⟩ := Person.read (d := 26) ok
    exact ⟨y, n, dec, is, tests n y _ _ _ is h⟩

theorem holds_device (s : Sees t place ref ctx) (hd : Is ctx red Δ d personDatumTy dv) (is : v.Is dv) (h : CRL.Holds ctx red Δ (device d)) : Device t v := by
  obtain ⟨_, i1, isR⟩ := is_field (i := 1) hd rfl is.1
  obtain ⟨_, i0, rfl⟩ := is_field (i := 0) i1 rfl isR.1
  obtain ⟨x, hx, p, h⟩ := holds_any (xs := v.rules.devices.map .bytes) i0 h
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
  exact ⟨w, hw, holds_approved s is_bound h⟩

theorem holds_chosen (s : Sees t place ref ctx) (hd : Is ctx red Δ d personDatumTy dv) (is : v.Is dv) (h : CRL.Holds ctx red Δ (chosen d)) : Chosen t v := by
  obtain ⟨_, i1, isR⟩ := is_field (i := 1) hd rfl is.1
  obtain ⟨_, im, are⟩ := is_field (i := 1) i1 rfl isR.2.1
  obtain ⟨_, i2, rfl⟩ := is_field (i := 2) i1 rfl isR.2.2.1
  exact holds_enough im are i2 (fun _ _ _ _ hb h => holds_approved s hb h) h

theorem holds_either (s : Sees t place ref ctx) (hd : Is ctx red Δ d personDatumTy dv) (is : v.Is dv) (h : CRL.Holds ctx red Δ (or2 (device d) (chosen d))) :
    Device t v ∨ Chosen t v := (holds_or2 h).imp (holds_device s hd is) (holds_chosen s hd is)

theorem holds_someone {r : PersonRules} {x : Val} (hr : Is ctx red Δ a personRulesTy x) (is : r.Is x) (h : CRL.Holds ctx red Δ (someone a)) : r.devices ≠ [] := by
  obtain ⟨_, i0, rfl⟩ := is_field (i := 0) hr rfl is.1
  obtain ⟨x, hx, _⟩ := holds_any (xs := r.devices.map .bytes) i0 h
  intro e
  simp [e] at hx

theorem holds_settled (hd : Is ctx red Δ d personDatumTy dv) (is : v.Is dv) (h : CRL.Holds ctx red Δ (settled d)) : v.pending = none := by
  obtain ⟨x, i0, isP⟩ := is_field (i := 0) hd rfl is.2
  have := holds_isNone i0 h
  subst this
  cases e : v.pending with
  | none => rfl
  | some p => rw [e] at isP; obtain ⟨_, e, _⟩ := isP; cases e

theorem holds_kept {n : Person} {nv : Val} (hd : Is ctx red Δ d personDatumTy dv) (is : v.Is dv) (hn : Is ctx red Δ a personDatumTy nv) (isN : n.Is nv)
    (h : CRL.Holds ctx red Δ (kept d a)) : n.rules = v.rules := by
  obtain ⟨_, i1, isR⟩ := is_field (i := 1) hd rfl is.1
  obtain ⟨_, j1, isR'⟩ := is_field (i := 1) hn rfl isN.1
  exact agrees_rules (holds_eq j1 i1 h) isR' isR

/-- What `has` finds in the change under way. -/
theorem holds_pending {test : Term → Term} (hd : Is ctx red Δ d personDatumTy dv) (is : v.Is dv) (h : CRL.Holds ctx red Δ (has (get d 0) test)) :
    ∃ p x, v.pending = some p ∧ p.Is x ∧ CRL.Holds ctx red ((pendingTy, x) :: Δ) (test (bound Δ.length)) := by
  obtain ⟨x, i0, isP⟩ := is_field (i := 0) hd rfl is.2
  obtain ⟨y, e, h⟩ := holds_has i0 h
  cases hp : v.pending with
  | none => rw [hp] at isP; cases e.symm.trans isP
  | some p =>
    rw [hp] at isP
    obtain ⟨z, e', isP⟩ := isP
    have : y = z := by simpa [someVal] using e.symm.trans e'
    subst this
    exact ⟨p, y, rfl, isP, h⟩

theorem accepts_moves (s : Sees t place ref ctx) (one : OneNext t) (hown : t.loaded.inputs[i]? = some own) (small : ∀ e ∈ own.resources, e.quantity < 2 ^ 256)
    (smallOut : ∀ p ∈ t.loaded.outputs.zip t.body.proposedOutputs, ∀ e ∈ p.1.resources, e.quantity < 2 ^ 256)
    (hd : Is ctx red Δ d personDatumTy dv) (is : v.Is dv) (hi : Is ctx red Δ it .u64 (.uint i)) {k : Nat} {arm : Term}
    (harm : [add d it, change d it, finish d it, propose d it, stop d it, use d it][k]? = some arm) (run : CRL.Accepts ctx red Δ arm) : Moves t i own v := by
  have never : ∀ Δ', CRL.Holds ctx red Δ' no → False := fun _ h => no_holds h
  match k, harm with
  | 0, harm =>
    cases harm
    obtain ⟨dev, goes⟩ : CRL.Holds ctx red Δ _ ∧ CRL.Holds ctx red Δ _ := accepts_rules run
    refine .inr (.inl ⟨holds_device s hd is dev, holds_goes s hown small smallOut hi never (fun n y o q m isN h => ?_) goes⟩)
    have hn := is_bound (ctx := ctx) (red := red) (Δ := o :: q :: m :: Δ) (p := (personDatumTy, y))
    have hd := hd.inside [(personDatumTy, y), o, q, m]
    obtain ⟨h0, h1, h2, h3, h4⟩ := holds_all h
    obtain ⟨_, n0, nP⟩ := is_field (i := 0) hn rfl isN.2
    obtain ⟨_, d0, dP⟩ := is_field (i := 0) hd rfl is.2
    obtain ⟨_, n1, nR⟩ := is_field (i := 1) hn rfl isN.1
    obtain ⟨_, d1, dR⟩ := is_field (i := 1) hd rfl is.1
    obtain ⟨_, nm, nM⟩ := is_field (i := 1) n1 rfl nR.2.1
    obtain ⟨_, dm, dM⟩ := is_field (i := 1) d1 rfl dR.2.1
    obtain ⟨_, nt, nT⟩ := is_field (i := 2) n1 rfl nR.2.2.1
    obtain ⟨_, dt, dT⟩ := is_field (i := 2) d1 rfl dR.2.2.1
    obtain ⟨_, nw, nW⟩ := is_field (i := 3) n1 rfl nR.2.2.2
    obtain ⟨_, dw, dW⟩ := is_field (i := 3) d1 rfl dR.2.2.2
    obtain ⟨_, nd, rfl⟩ := is_field (i := 0) n1 rfl nR.1
    obtain ⟨_, dd, rfl⟩ := is_field (i := 0) d1 rfl dR.1
    refine ⟨agrees_opt agrees_pending (holds_eq n0 d0 h0) nP dP, agrees_members (holds_eq nm dm h1) nM dM, agrees_nat (holds_eq nt dt h2) nT dT,
      agrees_nat (holds_eq nw dw h3) nW dW, fun w hw => ?_⟩
    obtain ⟨p, h⟩ := holds_every (xs := v.rules.devices.map .bytes) dd h4 (.bytes w) (List.mem_map_of_mem hw)
    exact holds_contains nd.push2 is_bound h
  | 1, harm =>
    cases harm
    obtain ⟨dev, ch, goes⟩ : CRL.Holds ctx red Δ _ ∧ CRL.Holds ctx red Δ _ ∧ CRL.Holds ctx red Δ _ := accepts_rules run
    refine .inr (.inr (.inr (.inr (.inl ⟨holds_device s hd is dev, holds_chosen s hd is ch, holds_goes s hown small smallOut hi never (fun n y o q m isN h => ?_) goes⟩))))
    have hn := is_bound (ctx := ctx) (red := red) (Δ := o :: q :: m :: Δ) (p := (personDatumTy, y))
    obtain ⟨done_, some_⟩ := holds_and2 h
    obtain ⟨_, n1, nR⟩ := is_field (i := 1) hn rfl isN.1
    exact ⟨holds_settled hn isN done_, holds_someone n1 nR some_⟩
  | 2, harm =>
    cases harm
    obtain ⟨due, goes⟩ : CRL.Holds ctx red Δ _ ∧ CRL.Holds ctx red Δ _ := accepts_rules run
    obtain ⟨p, x, hp, isP, h⟩ := holds_pending (test := fun p => le (get p 0) now) hd is due
    obtain ⟨_, p0, rfl⟩ := is_field (i := 0) (is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (pendingTy, x))) rfl isP.1
    refine .inr (.inr (.inr (.inr (.inr ⟨p, hp, s.now ▸ holds_le p0 is_now rfl rfl h, holds_goes s hown small smallOut hi never (fun n y o q m isN h => ?_) goes⟩))))
    have hn := is_bound (ctx := ctx) (red := red) (Δ := o :: q :: m :: Δ) (p := (personDatumTy, y))
    obtain ⟨done_, same⟩ := holds_and2 h
    refine ⟨holds_settled hn isN done_, ?_⟩
    obtain ⟨p', x', hp', isP', h⟩ := holds_pending (hd.inside [(personDatumTy, y), o, q, m]) is same
    cases hp.symm.trans hp'
    obtain ⟨_, p1, pR⟩ := is_field (i := 1) (is_bound (ctx := ctx) (red := red) (Δ := (personDatumTy, y) :: o :: q :: m :: Δ) (p := (pendingTy, x'))) rfl isP'.2
    obtain ⟨_, n1, nR⟩ := is_field (i := 1) hn.push rfl isN.1
    exact (agrees_rules (holds_eq p1 n1 h) pR nR).symm
  | 3, harm =>
    cases harm
    obtain ⟨who, goes, waits⟩ : CRL.Holds ctx red Δ _ ∧ CRL.Holds ctx red Δ _ ∧ CRL.Holds ctx red Δ _ := accepts_rules run
    have goes := holds_goes (P := fun n => n.rules = v.rules ∧ ∃ p, n.pending = some p ∧ p.rules.devices ≠ []) s hown small smallOut hi never (fun n y o q m isN h => by
      have hn := is_bound (ctx := ctx) (red := red) (Δ := o :: q :: m :: Δ) (p := (personDatumTy, y))
      obtain ⟨same, h⟩ := holds_and2 h
      obtain ⟨p, x, hp, isP, h⟩ := holds_pending hn isN h
      obtain ⟨_, p1, pR⟩ := is_field (i := 1) (is_bound (ctx := ctx) (red := red) (Δ := (personDatumTy, y) :: o :: q :: m :: Δ) (p := (pendingTy, x))) rfl isP.2
      exact ⟨holds_kept (hd.inside [(personDatumTy, y), o, q, m]) is hn isN same, p, hp, holds_someone p1 pR h⟩) goes
    have waits := holds_goes (P := fun n => ∃ p, n.pending = some p ∧ t.effectiveTimeMs + v.rules.waitMs ≤ p.readyAtMs) s hown small smallOut hi never (fun n y o q m isN h => by
      have hn := is_bound (ctx := ctx) (red := red) (Δ := o :: q :: m :: Δ) (p := (personDatumTy, y))
      obtain ⟨p, x, hp, isP, h⟩ := holds_pending hn isN h
      obtain ⟨_, d1, dR⟩ := is_field (i := 1) (hd.inside [(pendingTy, x), (personDatumTy, y), o, q, m]) rfl is.1
      obtain ⟨_, d3, rfl⟩ := is_field (i := 3) d1 rfl dR.2.2.2
      obtain ⟨_, p0, rfl⟩ := is_field (i := 0) (is_bound (ctx := ctx) (red := red) (Δ := (personDatumTy, y) :: o :: q :: m :: Δ) (p := (pendingTy, x))) rfl isP.1
      obtain ⟨z, e, h⟩ := holds_has (is_add is_now d3) h
      split at e
      · have e : z = .uint (ctx.effectiveTimeMs + v.rules.waitMs) := by simpa [someVal, eq_comm] using e
        subst e
        exact ⟨p, hp, s.now ▸ holds_le is_bound p0.push rfl rfl h⟩
      · cases e) waits
    refine .inr (.inr (.inl ⟨holds_either s hd is who, (goes.and one waits).mono (fun n h => ?_) id⟩))
    obtain ⟨⟨same, p, hp, some_⟩, p', hp', wait⟩ := h
    cases hp.symm.trans hp'
    exact ⟨same, p, hp, some_, wait⟩
  | 4, harm =>
    cases harm
    obtain ⟨who, goes⟩ : CRL.Holds ctx red Δ _ ∧ CRL.Holds ctx red Δ _ := accepts_rules run
    refine .inr (.inr (.inr (.inl ⟨holds_either s hd is who, holds_goes s hown small smallOut hi never (fun n y o q m isN h => ?_) goes⟩)))
    have hn := is_bound (ctx := ctx) (red := red) (Δ := o :: q :: m :: Δ) (p := (personDatumTy, y))
    obtain ⟨same, done_⟩ := holds_and2 h
    exact ⟨holds_kept (hd.inside [(personDatumTy, y), o, q, m]) is hn isN same, holds_settled hn isN done_⟩
  | 5, harm =>
    cases harm
    obtain ⟨dev, goes⟩ : CRL.Holds ctx red Δ _ ∧ CRL.Holds ctx red Δ _ := accepts_rules run
    exact .inl ⟨holds_device s hd is dev, holds_goes s hown small smallOut hi (fun _ _ => trivial) (fun n y o q m isN (h : CRL.Holds ctx red _ (eq (bound (Δ.length + 3)) d)) =>
      agrees_person (holds_eq (is_bound (Δ := o :: q :: m :: Δ) (p := (personDatumTy, y))) (hd.inside [(personDatumTy, y), o, q, m]) h) isN is) goes⟩
  | k+6, harm => simp at harm

end rules

section accepted
variable {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} {o : VersionedObject} {ref : Digest32}

theorem one_next (h : transition c s tx = .accepted a) : OneNext (seen c s tx a) := by
  have made := (syntax_ok (accepted_stages h).syntaxOk).2.2.1
  have first : ∀ (i j : Nat) (p : ProposedObject), tx.body.proposedOutputs[j]? = some p → p.identity = .successor i → ∀ q ∈ tx.body.proposedOutputs.take j, q.identity ≠ .successor i := by
    intro i j p hp next
    obtain ⟨r, _, e⟩ := collect_get (materialize_ok made).1 (show tx.body.proposedOutputs.zipIdx[j]? = some (p, j) by simp [hp])
    rcases outputRef_ok e with ⟨fresh, _⟩ | ⟨i', _, next', _, _, before⟩
    · exact absurd next (fresh i)
    · cases next.symm.trans next'; exact before
  intro i p hp q hq next next'
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hp
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hq
  have hj' := (List.getElem?_zip_eq_some.mp hj).2
  have hk' := (List.getElem?_zip_eq_some.mp hk).2
  have before : ∀ {m n : Nat} {x y : ProposedObject}, m < n → tx.body.proposedOutputs[m]? = some x → tx.body.proposedOutputs[n]? = some y →
      x.identity = .successor i → y.identity = .successor i → False := fun lt hx hy ex ey =>
    first i _ _ hy ey _ (List.mem_iff_getElem?.mpr ⟨_, by rw [List.getElem?_take_of_lt lt]; exact hx⟩) ex
  rcases Nat.lt_trichotomy j k with lt | rfl | lt
  · exact (before lt hj' hk' next next').elim
  · exact Option.some.inj (hj.symm.trans hk)
  · exact (before lt hk' hj' next' next).elim

/-- **Only a device acts in a person's name, and the account only goes on.** In any accepted transition,
    whatever else it does, where an object guarded by the person program is spent, its accounts are drawn
    on, or an allowance over them is granted or revoked: a device its terms list signed the transition or
    approved its plan, or the object is consumed in one of the other ways `Moves` lists.

    `known` says the ledger's program under the guard's reference is the person program. -/
theorem person_acts (h : transition c s tx = .accepted a) {place : PredicateTarget} (name : InItsName (seen c s tx a) o place)
    (guard : o.ownership.program = some ref) (known : (knownTo s tx.body a.authorized.published).program ref = some person) :
    ∃ d v, decodeLedgerCbor o.datum = .ok d ∧ Person.Is v d ∧ match place with
      | .input i => Moves (seen c s tx a) i o v
      | _ => Device (seen c s tx a) v := by
  obtain ⟨judged, datum⟩ := name_judged h name guard
  obtain ⟨ctx, raw, τ, sees, hraw, dec, ok, small, smallOut, res⟩ := ran_sees known judged
  cases datum.symm.trans hraw
  obtain ⟨v, is⟩ := Person.read (d := 26) ok
  refine ⟨_, v, dec, is, ?_⟩
  have run : CRL.Accepts ctx personRedeemerTy [(personRedeemerTy, ctx.redeemerVal), (personDatumTy, ctx.targetDatumVal)] body := ⟨_, res⟩
  have it := is_target (ctx := ctx) (red := personRedeemerTy) (Δ := [(personRedeemerTy, ctx.redeemerVal), (personDatumTy, ctx.targetDatumVal)])
  rw [sees.target] at it
  have hd : Is ctx personRedeemerTy [(personRedeemerTy, ctx.redeemerVal), (personDatumTy, ctx.targetDatumVal)] (bound 0) personDatumTy ctx.targetDatumVal :=
    (is_bound (Δ := []) (p := (personDatumTy, ctx.targetDatumVal))).push
  have hr := is_bound (ctx := ctx) (red := personRedeemerTy) (Δ := [(personDatumTy, ctx.targetDatumVal)]) (p := (personRedeemerTy, ctx.redeemerVal))
  have named : ∀ p : Ty × Val, CRL.Accepts ctx personRedeemerTy [p, (personRedeemerTy, ctx.redeemerVal), (personDatumTy, ctx.targetDatumVal)]
      (cases (bound 1) [fun _ => reject 1331, fun _ => reject 1331, fun _ => reject 1331, fun _ => reject 1331, fun _ => reject 1331, fun _ => rules [(device (bound 0), 1332)]]) →
      Device (seen c s tx a) v := fun p run => by
    obtain ⟨k, name, σ, y, arm, _, _, harm, run⟩ := gives_cases doneNe hr.push run
    match k, harm with
    | 0, harm | 1, harm | 2, harm | 3, harm | 4, harm => cases harm; exact (no_reject run).elim
    | 5, harm => cases harm; exact holds_device sees hd.push2 is (accepts_rules run)
    | k+6, harm => simp at harm
  cases place with
  | grant i => exact named _ (gives_case doneNe it (k := 0) rfl (by decide) run rfl)
  | revocation i => exact named _ (gives_case doneNe it (k := 4) rfl (by decide) run rfl)
  | withdrawal i => exact named _ (gives_case doneNe it (k := 5) rfl (by decide) run rfl)
  | input i =>
    have run := gives_case doneNe it (k := 1) rfl (by decide) run rfl
    obtain ⟨k, name', σ, y, arm, _, _, harm, run⟩ := gives_cases doneNe hr.push run
    refine accepts_moves sees (one_next h) name (small o (List.mem_of_getElem? name)) smallOut hd.push2 is (is_bound' (p := (.u64, .uint i))) (k := k) ?_ run
    match k, harm with
    | 0, harm | 1, harm | 2, harm | 3, harm | 4, harm | 5, harm => cases harm; rfl
    | k+6, harm => simp at harm
  | _ => exact name.elim

/-- **Whoever has only one device cannot shut out the others.** In any accepted transition that consumes a
    person's account, the account goes on, and: every device stays on it, unless a device and enough of
    the people chosen for recovery agreed, or a change under way before had waited its time and takes over
    as it was; and a change under way after is the one from before, or is ready no sooner than the wait. -/
theorem person_stays (h : transition c s tx = .accepted a) {i : Nat} (ho : a.authorized.loaded.inputs[i]? = some o)
    (guard : o.ownership.program = some ref) (known : (knownTo s tx.body a.authorized.published).program ref = some person) :
    ∃ d v, decodeLedgerCbor o.datum = .ok d ∧ Person.Is v d ∧ Goes (seen c s tx a) i o (Device (seen c s tx a) v) fun n =>
      ((∀ w ∈ v.rules.devices, w ∈ n.rules.devices) ∨ (Device (seen c s tx a) v ∧ Chosen (seen c s tx a) v) ∨
        ∃ p, v.pending = some p ∧ p.readyAtMs ≤ c.effectiveTimeMs ∧ n.rules = p.rules) ∧
      ∀ p, n.pending = some p → v.pending = some p ∨ c.effectiveTimeMs + v.rules.waitMs ≤ p.readyAtMs := by
  obtain ⟨d, v, dec, is, moves⟩ := person_acts h (place := .input i) ho guard known
  refine ⟨d, v, dec, is, ?_⟩
  rcases moves with ⟨dev, g⟩ | ⟨_, g⟩ | ⟨_, g⟩ | ⟨_, g⟩ | ⟨dev, ch, g⟩ | ⟨p, hp, due, g⟩
  · exact g.mono (fun n e => by subst e; exact ⟨.inl fun _ h => h, fun _ h => .inl h⟩) fun _ => dev
  · exact g.mono (fun n ⟨same, _, _, _, all_⟩ => ⟨.inl all_, fun _ h => .inl (same ▸ h)⟩) False.elim
  · exact g.mono (fun n ⟨same, p, hp, _, wait⟩ => ⟨.inl (same ▸ fun _ h => h), fun q hq => .inr (by cases hp.symm.trans hq; exact wait)⟩) False.elim
  · exact g.mono (fun n ⟨same, none_⟩ => ⟨.inl (same ▸ fun _ h => h), fun q hq => by rw [none_] at hq; cases hq⟩) False.elim
  · exact g.mono (fun n ⟨none_, _⟩ => ⟨.inr (.inl ⟨dev, ch⟩), fun q hq => by rw [none_] at hq; cases hq⟩) False.elim
  · exact g.mono (fun n ⟨none_, same⟩ => ⟨.inr (.inr ⟨p, hp, due, same⟩), fun q hq => by rw [none_] at hq; cases hq⟩) False.elim

end accepted
end PersonProgram
end ChronologLedger
