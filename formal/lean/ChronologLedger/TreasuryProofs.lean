import ChronologLedger.KitTerms
import ChronologLedger.Treasury

/-!
# What treasuries and motions guarantee

For every accepted transition, whatever else it does. Nothing is done with a treasury or in its name
unless members of enough weight agreed to this very transition (`treasury_agrees`): spending it, drawing
on its accounts, granting and revoking allowances. A motion's money goes to its payee in time and with
the consent of members of enough weight, or back; either way all of it (`motion_settles`).

To agree is to sign the transition, or a statement that names its plan or the motion
(`statements_signed`: a statement a transition relies on was signed by all its signers).
-/

namespace ChronologLedger

open CRL Build Bridge Kit

/-! ## Groups -/

structure Member where
  who : PrincipalId
  weight : Nat
def Member.Is (m : Member) (x : Val) : Prop := FieldIs x "who" (BytesIs m.who) ∧ FieldIs x "weight" (NatIs m.weight)

def ListIs {α : Type} (P : α → Val → Prop) : List α → List Val → Prop
  | [], [] => True
  | a :: as, x :: xs => P a x ∧ ListIs P as xs
  | _, _ => False
def MembersAre (ms : List Member) (x : Val) : Prop := ∃ xs, x = .array xs ∧ ListIs Member.Is ms xs

theorem read_list {α : Type} {P : α → Val → Prop} : ∀ {xs : List Val}, (∀ x ∈ xs, ∃ a, P a x) → ∃ as, ListIs P as xs
  | [], _ => ⟨[], trivial⟩
  | x :: xs, h => by
    obtain ⟨a, ha⟩ := h x List.mem_cons_self
    obtain ⟨as, has⟩ := read_list fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨a :: as, ha, has⟩

theorem read_members {d : Nat} {x : Val} (h : conformsAt (d+3) membersTy x = true) : ∃ ms, MembersAre ms x := by
  cases x with
  | array xs =>
    obtain ⟨ms, are⟩ := read_list (P := Member.Is) fun y hy => by
      have ok := (conforms_each h).2 y hy
      obtain ⟨w, hw⟩ := read_field ok (name := "who") (t := .bytes32) (by simp) read_bytes
      obtain ⟨n, hn⟩ := read_field ok (name := "weight") (t := .u64) (by simp) read_nat
      exact ⟨⟨w, n⟩, hw, hn⟩
    exact ⟨ms, xs, rfl, are⟩
  | _ => simp [membersTy, conformsAt] at h

/-- Some of the members for whom `agreed` holds together weigh at least `threshold`. -/
def Enough (agreed : PrincipalId → Prop) (members : List Member) (threshold : Nat) : Prop :=
  ∃ ms : List Member, ms.Sublist members ∧ (∀ m ∈ ms, agreed m.who) ∧ threshold ≤ (ms.map (·.weight)).sum

/-- A statement of type `kind`, signed by `who`, whose payload reads as something `says` holds for. -/
def States (t : CheckedTx) (kind : Digest32) (who : PrincipalId) (says : Val → Prop) : Prop :=
  ∃ x ∈ t.statements, x.2.typeId = kind ∧ who ∈ x.2.signers ∧ ∃ y, decodeLedgerCbor x.2.payload = .ok y ∧ says y

/-- `who` signed the transition, or approved its plan apart. -/
def Agreed (t : CheckedTx) (who : PrincipalId) : Prop := who ∈ t.body.requiredSigners ∨
  States t treasuryApprovalType who fun y => ∃ plan, planId t.body = .ok plan ∧ FieldIs y "plan" (BytesIs plan)

/-- `who` signed the transition, or consented to the motion `own` as it is. -/
def Consented (t : CheckedTx) (own : VersionedObject) (who : PrincipalId) : Prop := who ∈ t.body.requiredSigners ∨
  States t motionConsentType who fun y => FieldIs y "motion" (BytesIs own.ref.objectId) ∧ FieldIs y "version" (NatIs own.ref.version)

namespace TreasuryProgram

section rules
variable {ctx : TransitionContext} {red : Ty} {Δ : Scope} {a b d : Term} {dv w : Val} {t : CheckedTx} {place : PredicateTarget} {ref : Digest32}

theorem weigh_le {P : PrincipalId → Prop} {test : Term → Term} {ms : List Member} {x : Val} (hm : Is ctx red Δ a membersTy x) (are : MembersAre ms x)
    (tests : ∀ (p q : Ty × Val) (b : Term) (who : PrincipalId), Is ctx red (p :: q :: Δ) b .bytes32 (.bytes who) → CRL.Holds ctx red (p :: q :: Δ) (test b) → P who)
    (h : Gives ctx red Δ (weigh a test) (.ok w)) : ∃ n, w = .uint n ∧ Enough P ms n := by
  obtain ⟨xs, rfl, are⟩ := are
  obtain ⟨σ, acc, hi, folds⟩ := gives_fold hm h
  obtain ⟨rfl, start⟩ := is_u64 [] _ _ hi
  have sums : ∀ k, acc = .uint k → ∃ n, w = .uint n ∧ ∃ sub : List Member, sub.Sublist ms ∧ (∀ m ∈ sub, P m.who) ∧ n ≤ k + (sub.map (·.weight)).sum := by
    clear hm hi start h
    induction folds generalizing ms with
    | nil acc =>
      intro k hk
      exact ⟨k, hk, [], List.nil_sublist _, by simp, by simp⟩
    | @cons x xs acc next out step _ ih =>
      rintro k rfl
      cases ms with
      | nil => exact are.elim
      | cons m ms =>
        obtain ⟨⟨isWho, isWeight⟩, are⟩ := are
        have inM := is_bound (ctx := ctx) (red := red) (Δ := (.u64, .uint k) :: Δ) (p := (memberTy, x))
        have skip : next = .uint k → ∃ n, out = .uint n ∧ ∃ sub : List Member, sub.Sublist (m :: ms) ∧ (∀ m ∈ sub, P m.who) ∧ n ≤ k + (sub.map (·.weight)).sum := fun e => by
          obtain ⟨n, hn, sub, some_, all_, le⟩ := ih are k e
          exact ⟨n, hn, sub, some_.cons _, all_, le⟩
        rcases gives_ite okNe step with ⟨yes_, g⟩ | ⟨_, g⟩
        · obtain ⟨_, iw, rfl⟩ := is_field (i := 1) inM rfl isWho
          obtain ⟨_, i0, rfl⟩ := is_field (i := 0) inM rfl isWeight
          rcases is_matchOpt okNe (is_add is_bound' i0) g with ⟨_, g⟩ | ⟨y, e, g⟩
          · exact skip (is_bound'.gives g)
          · split at e
            · cases e
              obtain ⟨n, hn, sub, some_, all_, le⟩ := ih are _ (is_bound.gives g)
              refine ⟨n, hn, m :: sub, some_.cons_cons _, ?_, by simp only [List.map_cons, List.sum_cons]; omega⟩
              intro y hy
              rcases List.mem_cons.mp hy with rfl | hy
              · exact tests _ _ _ _ iw yes_
              · exact all_ y hy
            · cases e
        · exact skip (is_bound'.gives g)
  obtain ⟨n, hn, sub, some_, all_, le⟩ := sums _ start
  exact ⟨n, hn, sub, some_, all_, by simpa using le⟩

theorem holds_states (s : Sees t place ref ctx) {kind : Digest32} {ty : Ty} {who : PrincipalId} {test : Term → Term} {says : Val → Prop}
    (hb : Is ctx red Δ b .bytes32 (.bytes who))
    (means : ∀ (y : Val) (p q : Ty × Val), conforms ty y = true → CRL.Holds ctx red ((ty, y) :: p :: q :: Δ) (test (bound (Δ.length + 2))) → says y)
    (h : CRL.Holds ctx red Δ (states kind ty b test)) : States t kind who says := by
  obtain ⟨x, hx, p, h⟩ := holds_any is_statements h
  rw [s.statements] at hx
  obtain ⟨st, mem, rfl⟩ := List.mem_map.mp hx
  have inS := is_bound (ctx := ctx) (red := red) (Δ := p :: Δ) (p := (statementTy, statementView st))
  obtain ⟨isKind, signed, says_⟩ := holds_all h
  obtain ⟨y, dec, ok, h⟩ := holds_decode (is_get (i := 1) (v := .bytes st.2.payload) inS rfl (by simp [statementView, fields, CborVal.field?])) says_
  exact ⟨st, mem, holds_eq_bytes (is_get (i := 3) inS rfl (by simp [statementView, fields, CborVal.field?])) is_id isKind,
    holds_contains (is_get (i := 2) (v := byteStrings st.2.signers) inS rfl (by simp [statementView, fields, CborVal.field?])) hb.push2 signed,
    y, dec, means y _ _ ok h⟩

theorem holds_approved (s : Sees t place ref ctx) {who : PrincipalId} (hb : Is ctx red Δ b .bytes32 (.bytes who))
    (h : CRL.Holds ctx red Δ (or2 (signedBy b) (approvedBy b))) : Agreed t who := by
  rcases holds_or2 h with h | h
  · exact .inl (s.signers ▸ holds_signedBy hb h)
  · refine .inr (holds_states s hb (fun y p q ok h => ?_) h)
    obtain ⟨plan, hp⟩ := read_field (d := 32) (fs := [("plan", .bytes32)]) ok (name := "plan") (t := .bytes32) (by simp) read_bytes
    obtain ⟨_, i0, rfl⟩ := is_field (i := 0) (is_bound (ctx := ctx) (red := red) (Δ := p :: q :: Δ) (p := (approvalTy, y))) rfl hp
    have := holds_eq_bytes i0 is_plan h
    exact ⟨plan, this ▸ s.plan, hp⟩

theorem holds_consents (s : Sees t place ref ctx) {who : PrincipalId} {own : VersionedObject} (hm : Is ctx red Δ a objectTy (objectView own))
    (hb : Is ctx red Δ b .bytes32 (.bytes who)) (h : CRL.Holds ctx red Δ (or2 (signedBy b) (consents a b))) : Consented t own who := by
  rcases holds_or2 h with h | h
  · exact .inl (s.signers ▸ holds_signedBy hb h)
  · refine .inr (holds_states s hb (fun y p q ok h => ?_) h)
    obtain ⟨m, hm'⟩ := read_field (d := 32) (fs := [("motion", .bytes32), ("version", .u64)]) ok (name := "motion") (t := .bytes32) (by simp) read_bytes
    obtain ⟨n, hn⟩ := read_field (d := 32) (fs := [("motion", .bytes32), ("version", .u64)]) ok (name := "version") (t := .u64) (by simp) read_nat
    have inC := is_bound (ctx := ctx) (red := red) (Δ := p :: q :: Δ) (p := (consentTy, y))
    obtain ⟨_, i0, rfl⟩ := is_field (i := 0) inC rfl hm'
    obtain ⟨_, i1, rfl⟩ := is_field (i := 1) inC rfl hn
    obtain ⟨e0, e1⟩ := holds_and2 h
    have m' := holds_eq_bytes i0 (is_get (i := 3) (hm.inside [_, _, _]) rfl (by shows)) e0
    have n' := holds_eq_uint i1 (is_get (i := 7) (hm.inside [_, _, _]) rfl (by shows)) e1
    exact ⟨m' ▸ hm', n' ▸ hn⟩

/-! ## All of what a motion holds -/

/-- What an entry is of, how much, and which units. -/
def shown (e : ResourceEntry) : ResourceId × Nat × List Digest32 := (e.resourceId, e.quantity, e.unitIds)

theorem same_entry {n : Nat} {e e' : ResourceEntry} (small : e.quantity < 2 ^ 256) (small' : e'.quantity < 2 ^ 256)
    (h : valEq (n + 3) (entryView e) (entryView e') = true) : shown e = shown e' := by
  have look : ∀ e : ResourceEntry, (entryView e).field? "resourceId" = some (.bytes e.resourceId) ∧ (entryView e).field? "amount" = some (amountBytes e.quantity) ∧
      (entryView e).field? "units" = some (byteStrings e.unitIds) := fun e => by simp [entryView, fields, CborVal.field?]
  obtain ⟨x, hx, sameId⟩ := valEq_look h (look e).1
  obtain ⟨y, hy, sameAmount⟩ := valEq_look h (look e).2.1
  obtain ⟨z, hz, sameUnits⟩ := valEq_look h (look e).2.2
  rw [(look e').1] at hx; rw [(look e').2.1] at hy; rw [(look e').2.2] at hz
  cases hx; cases hy; cases hz
  have i := valEq_bytes sameId
  have q := valEq_bytes (x := bigEndian 32 e.quantity) sameAmount
  have u := valEq_byteStrings sameUnits
  simp only [CborVal.bytes.injEq] at i
  have q := congrArg asNat q
  rw [show amountBytes e'.quantity = .bytes (bigEndian 32 e'.quantity) from rfl, asNat_u256, asNat_u256, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt small'] at q
  have u : e'.unitIds = e.unitIds := by
    have := (List.map_inj_right (f := CborVal.bytes) (fun a b e => by simpa using e)).mp (CborVal.array.inj u)
    exact this
  simp only [Option.some.injEq] at q
  simp [shown, i, q, u]

theorem same_entries {n : Nat} : ∀ {es es' : List ResourceEntry}, (∀ e ∈ es, e.quantity < 2 ^ 256) → (∀ e ∈ es', e.quantity < 2 ^ 256) →
    valEq (n + 4) (.array (es.map entryView)) (.array (es'.map entryView)) = true → es.map shown = es'.map shown
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [valEq] at h
  | _ :: _, [], _, _, h => by simp [valEq] at h
  | e :: es, e' :: es', small, small', h => by
    have both : valEq (n + 3) (entryView e) (entryView e') = true ∧ valEq (n + 4) (.array (es.map entryView)) (.array (es'.map entryView)) = true := by
      simp only [valEq, List.map_cons, List.length_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h ⊢
      exact ⟨h.2.1, by omega, h.2.2⟩
    rw [List.map_cons, List.map_cons, same_entry (small e List.mem_cons_self) (small' e' List.mem_cons_self) both.1,
      same_entries (fun x hx => small x (List.mem_cons_of_mem _ hx)) (fun x hx => small' x (List.mem_cons_of_mem _ hx)) both.2]

/-- An output is allocated to input `i`, and every one that is belongs to `who` alone, carries no
    capability and holds all that `own` held and nothing else. -/
def PaysAll (t : CheckedTx) (i : Nat) (own : VersionedObject) (who : PrincipalId) : Prop :=
  (∃ p ∈ t.loaded.outputs.zip t.body.proposedOutputs, p.2.allocatedTo = some i) ∧
  ∀ p ∈ t.loaded.outputs.zip t.body.proposedOutputs, p.2.allocatedTo = some i →
    p.1.ownership = .ownedByPrincipal who ∧ p.1.capability = none ∧ p.1.resources.map shown = own.resources.map shown

variable {i : Nat} {own : VersionedObject} {it : Term}

theorem holds_paysAll (s : Sees t place ref ctx) (hown : t.loaded.inputs[i]? = some own) (small : ∀ e ∈ own.resources, e.quantity < 2 ^ 256)
    (smallOut : ∀ p ∈ t.loaded.outputs.zip t.body.proposedOutputs, ∀ e ∈ p.1.resources, e.quantity < 2 ^ 256) (hi : Is ctx red Δ it .u64 (.uint i))
    {k : Nat} {who : PrincipalId} (hw : Is ctx red Δ (get d k) .bytes32 (.bytes who)) (h : CRL.Holds ctx red Δ (paysAll d it k)) : PaysAll t i own who := by
  obtain ⟨y, e, h⟩ := holds_has (is_at is_inputs hi) h
  rw [s.inputs, List.getElem?_map, hown] at e
  cases e
  have inX := is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (objectTy, objectView own))
  obtain ⟨one, all_⟩ := holds_and2 h
  constructor
  · obtain ⟨y, hy, p, h⟩ := holds_any is_outputs one
    rw [s.outputs] at hy
    obtain ⟨⟨o, q⟩, mem, rfl⟩ := List.mem_map.mp hy
    exact ⟨(o, q), mem, holds_allocatedTo (is_bound (p := (outputTy, outputView o q))) hi.push.push2 h⟩
  · intro p mem mine
    obtain ⟨under, h⟩ := holds_every is_outputs all_ (outputView p.1 p.2) (by rw [s.outputs]; exact List.mem_map.mpr ⟨p, mem, rfl⟩)
    have inO := is_bound (ctx := ctx) (red := red) (Δ := under :: (objectTy, objectView own) :: Δ) (p := (outputTy, outputView p.1 p.2))
    rcases holds_or2 h with other | h
    · exact absurd mine (fails_allocatedTo inO hi.push.push2 (holds_not other))
    · obtain ⟨pays, same⟩ := holds_and2 h
      obtain ⟨owner, cap⟩ := holds_paysTo inO hw.push.push2 pays
      exact ⟨owner, cap, same_entries (n := 29) (smallOut p mem) small
        (holds_eq (is_get (i := 7) (v := .array (p.1.resources.map entryView)) inO rfl (by shows)) (is_get (i := 6) (v := .array (own.resources.map entryView)) inX.push2 rfl (by shows)) same)⟩

/-! ## The programs -/

/-- Terms of a motion: whom the money is for, to whom it goes back, until when it may be carried, and who decides. -/
structure Motion where
  members : List Member
  threshold : Nat
  payee : PrincipalId
  returnTo : PrincipalId
  closesMs : Nat
def Motion.Is (m : Motion) (x : Val) : Prop := FieldIs x "members" (MembersAre m.members) ∧ FieldIs x "threshold" (NatIs m.threshold) ∧
  FieldIs x "payee" (BytesIs m.payee) ∧ FieldIs x "returnTo" (BytesIs m.returnTo) ∧ FieldIs x "closesMs" (NatIs m.closesMs)

/-- Carried in time with the consent of enough members, or returned: after it closed, or by the payee. -/
def MotionSettled (t : CheckedTx) (i : Nat) (own : VersionedObject) (m : Motion) : Prop :=
  (t.effectiveTimeMs < m.closesMs ∧ Enough (Consented t own) m.members m.threshold ∧ PaysAll t i own m.payee) ∨
  ((m.closesMs ≤ t.effectiveTimeMs ∨ m.payee ∈ t.body.requiredSigners) ∧ PaysAll t i own m.returnTo)

theorem holds_enough {P : PrincipalId → Prop} {test : Term → Term} {ms : List Member} {x : Val} {n : Nat} (hm : Is ctx red Δ a membersTy x) (are : MembersAre ms x)
    (hn : Is ctx red Δ b .u64 (.uint n))
    (tests : ∀ (p q : Ty × Val) (b : Term) (who : PrincipalId), Is ctx red (p :: q :: Δ) b .bytes32 (.bytes who) → CRL.Holds ctx red (p :: q :: Δ) (test b) → P who)
    (h : CRL.Holds ctx red Δ (le b (weigh a test))) : Enough P ms n := by
  obtain ⟨_, _, p, q, gx, gy, ex, ey, le⟩ := holds_le_of h
  cases hn.gives gx
  obtain ⟨k, rfl, sub, some_, all_, enough⟩ := weigh_le hm are tests gy
  cases ex; cases ey
  exact ⟨sub, some_, all_, by omega⟩

theorem accepts_carry (s : Sees t place ref ctx) (hown : t.loaded.inputs[i]? = some own) (small : ∀ e ∈ own.resources, e.quantity < 2 ^ 256)
    (smallOut : ∀ p ∈ t.loaded.outputs.zip t.body.proposedOutputs, ∀ e ∈ p.1.resources, e.quantity < 2 ^ 256) {m : Motion}
    (hd : Is ctx red Δ d motionDatumTy dv) (is : m.Is dv) (hi : Is ctx red Δ it .u64 (.uint i)) (h : CRL.Accepts ctx red Δ (carry d it)) :
    MotionSettled t i own m := by
  obtain ⟨open_, agreed, pays⟩ : CRL.Holds ctx red Δ _ ∧ CRL.Holds ctx red Δ _ ∧ CRL.Holds ctx red Δ _ := accepts_rules h
  dsimp only at open_ agreed pays
  obtain ⟨members, threshold, payee, _, closes⟩ := is
  obtain ⟨_, i0, rfl⟩ := is_field (i := 0) hd rfl closes
  obtain ⟨_, i1, are⟩ := is_field (i := 1) hd rfl members
  obtain ⟨_, i2, rfl⟩ := is_field (i := 2) hd rfl payee
  obtain ⟨_, i4, rfl⟩ := is_field (i := 4) hd rfl threshold
  refine .inl ⟨s.now ▸ holds_lt is_now i0 rfl rfl open_, ?_, holds_paysAll s hown small smallOut hi i2 pays⟩
  obtain ⟨y, e, h⟩ := holds_has (is_at is_inputs hi) agreed
  rw [s.inputs, List.getElem?_map, hown] at e
  cases e
  have inX := is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (objectTy, objectView own))
  exact holds_enough i1.push are i4.push (fun p q b who hb h => holds_consents s inX.push2 hb h) h

theorem accepts_giveBack (s : Sees t place ref ctx) (hown : t.loaded.inputs[i]? = some own) (small : ∀ e ∈ own.resources, e.quantity < 2 ^ 256)
    (smallOut : ∀ p ∈ t.loaded.outputs.zip t.body.proposedOutputs, ∀ e ∈ p.1.resources, e.quantity < 2 ^ 256) {m : Motion}
    (hd : Is ctx red Δ d motionDatumTy dv) (is : m.Is dv) (hi : Is ctx red Δ it .u64 (.uint i)) (h : CRL.Accepts ctx red Δ (giveBack d it)) :
    MotionSettled t i own m := by
  obtain ⟨over, pays⟩ : CRL.Holds ctx red Δ _ ∧ CRL.Holds ctx red Δ _ := accepts_rules h
  dsimp only at over pays
  obtain ⟨_, _, payee, back, closes⟩ := is
  obtain ⟨_, i0, rfl⟩ := is_field (i := 0) hd rfl closes
  obtain ⟨_, i2, rfl⟩ := is_field (i := 2) hd rfl payee
  obtain ⟨_, i3, rfl⟩ := is_field (i := 3) hd rfl back
  refine .inr ⟨?_, holds_paysAll s hown small smallOut hi i3 pays⟩
  exact (holds_or2 over).imp (fun h => s.now ▸ holds_le i0 is_now rfl rfl h) (fun h => s.signers ▸ holds_signedBy i2 h)

theorem accepts_motion {τ : Ty} (s : Sees t (.input i) ref ctx) (hown : t.loaded.inputs[i]? = some own) (small : ∀ e ∈ own.resources, e.quantity < 2 ^ 256)
    (smallOut : ∀ p ∈ t.loaded.outputs.zip t.body.proposedOutputs, ∀ e ∈ p.1.resources, e.quantity < 2 ^ 256) {m : Motion} (is : m.Is ctx.targetDatumVal)
    (h : Res ctx motionRedeemerTy [motionRedeemerTy, motionDatumTy] [ctx.redeemerVal, ctx.targetDatumVal] (motionBody 2) τ (.done .accept)) :
    MotionSettled t i own m := by
  have run : CRL.Accepts ctx motionRedeemerTy [(motionRedeemerTy, ctx.redeemerVal), (motionDatumTy, ctx.targetDatumVal)] motionBody := ⟨_, h⟩
  have it := is_target (ctx := ctx) (red := motionRedeemerTy) (Δ := [(motionRedeemerTy, ctx.redeemerVal), (motionDatumTy, ctx.targetDatumVal)])
  rw [s.target] at it
  have run := gives_case doneNe it (k := 1) rfl (by decide) run rfl
  have hd : Is ctx motionRedeemerTy [(motionRedeemerTy, ctx.redeemerVal), (motionDatumTy, ctx.targetDatumVal)] (bound 0) motionDatumTy ctx.targetDatumVal :=
    (is_bound (Δ := []) (p := (motionDatumTy, ctx.targetDatumVal))).push
  have hr := is_bound (ctx := ctx) (red := motionRedeemerTy) (Δ := [(motionDatumTy, ctx.targetDatumVal)]) (p := (motionRedeemerTy, ctx.redeemerVal))
  have hi := is_bound (ctx := ctx) (red := motionRedeemerTy) (Δ := [(motionRedeemerTy, ctx.redeemerVal), (motionDatumTy, ctx.targetDatumVal)]) (p := (.u64, .uint i))
  obtain ⟨k, name, σ, y, arm, _, hk, harm, run⟩ := gives_cases doneNe hr.push run
  match k, hk, harm with
  | 0, _, harm => cases harm; exact accepts_carry s hown small smallOut hd.push2 is hi.push run
  | 1, _, harm => cases harm; exact accepts_giveBack s hown small smallOut hd.push2 is hi.push run
  | k+2, hk, _ => simp at hk

/-- What is done with the object `o`, or in its name: spending it, drawing on its accounts, granting and
    revoking allowances over them. -/
def InItsName (t : CheckedTx) (o : VersionedObject) : PredicateTarget → Prop
  | .input i => t.loaded.inputs[i]? = some o
  | .withdrawal i => ∃ w, t.body.withdrawals[i]? = some w ∧ owningObject t.loaded w.principalId = some o
  | .grant i => ∃ q, t.body.proposedOutputs[i]? = some q ∧ grantingObject t.loaded q = some o
  | .revocation i => ∃ id, t.body.revocations[i]? = some id ∧ revokingObject t.grants t.body.requiredSigners t.loaded id = some o
  | _ => False

theorem accepts_treasury {τ : Ty} {o : VersionedObject} (s : Sees t place ref ctx) (name : InItsName t o place) {ms : List Member} {n : Nat} {y z : Val}
    (hm : ctx.targetDatumVal.field? "members" = some y) (are : MembersAre ms y) (hn : ctx.targetDatumVal.field? "threshold" = some z) (isN : NatIs n z)
    (h : Res ctx unitTy [unitTy, treasuryDatumTy] [ctx.redeemerVal, ctx.targetDatumVal] (treasuryBody 2) τ (.done .accept)) :
    Enough (Agreed t) ms n := by
  have run : CRL.Accepts ctx unitTy [(unitTy, ctx.redeemerVal), (treasuryDatumTy, ctx.targetDatumVal)] treasuryBody := ⟨_, h⟩
  have it := is_target (ctx := ctx) (red := unitTy) (Δ := [(unitTy, ctx.redeemerVal), (treasuryDatumTy, ctx.targetDatumVal)])
  rw [s.target] at it
  have hd : Is ctx unitTy [(unitTy, ctx.redeemerVal), (treasuryDatumTy, ctx.targetDatumVal)] (bound 0) treasuryDatumTy ctx.targetDatumVal :=
    (is_bound (Δ := []) (p := (treasuryDatumTy, ctx.targetDatumVal))).push
  cases isN
  have agreed : ∀ p : Ty × Val, CRL.Accepts ctx unitTy [p, (unitTy, ctx.redeemerVal), (treasuryDatumTy, ctx.targetDatumVal)]
      (rules [(le (get (bound 0) 1) (weigh (get (bound 0) 0) fun who => or2 (signedBy who) (approvedBy who)), 1302)]) → Enough (Agreed t) ms n := fun p run =>
    holds_enough (is_get (i := 0) hd.push rfl hm) are (is_get (i := 1) hd.push rfl hn) (fun _ _ _ _ hb h => holds_approved s hb h) (accepts_rules run)
  cases place with
  | grant i => exact agreed _ (gives_case doneNe it (k := 0) rfl (by decide) run rfl)
  | input i => exact agreed _ (gives_case doneNe it (k := 1) rfl (by decide) run rfl)
  | revocation i => exact agreed _ (gives_case doneNe it (k := 4) rfl (by decide) run rfl)
  | withdrawal i => exact agreed _ (gives_case doneNe it (k := 5) rfl (by decide) run rfl)
  | _ => exact name.elim

end rules

section accepted
variable {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} {o : VersionedObject} {ref : Digest32}

/-- Whatever is done with a guarded object or in its name, its program judged, on its own datum. -/
theorem name_judged (h : transition c s tx = .accepted a) {place : PredicateTarget} (name : InItsName (seen c s tx a) o place) (guard : o.ownership.program = some ref) :
    Judged c s tx a place ref ∧ targetDatum (seen c s tx a) place = .ok o.datum := by
  refine ⟨required_judged h ?_, ?_⟩
  · simp only [requiredPredicates, otherPredicates, List.mem_append, List.mem_filterMap]
    cases place with
    | input i => exact .inl ⟨(o, i), List.mk_mem_zipIdx_iff_getElem?.mpr name, by simp [guard]⟩
    | withdrawal i =>
      obtain ⟨w, hw, own⟩ := name
      exact .inr (.inr (.inr (.inl ⟨(w, i), List.mk_mem_zipIdx_iff_getElem?.mpr hw, by simp [show owningObject a.authorized.loaded w.principalId = some o from own, guard]⟩)))
    | grant i =>
      obtain ⟨q, hq, own⟩ := name
      exact .inr (.inr (.inr (.inr (.inl ⟨(q, i), List.mk_mem_zipIdx_iff_getElem?.mpr hq, by simp [show grantingObject a.authorized.loaded q = some o from own, guard]⟩))))
    | revocation i =>
      obtain ⟨id, hid, own⟩ := name
      exact .inr (.inr (.inr (.inr (.inr ⟨(id, i), List.mk_mem_zipIdx_iff_getElem?.mpr hid,
        by simp [show revokingObject s.grants tx.body.requiredSigners a.authorized.loaded id = some o from own, guard]⟩))))
    | _ => exact name.elim
  · cases place with
    | input i => simp only [targetDatum, show (seen c s tx a).loaded.inputs[i]? = some o from name]
    | withdrawal i => obtain ⟨w, hw, own⟩ := name; simp only [targetDatum, hw, Option.bind_some, own]
    | grant i => obtain ⟨q, hq, own⟩ := name; simp only [targetDatum, hq, Option.bind_some, own]
    | revocation i => obtain ⟨id, hid, own⟩ := name; simp only [targetDatum, hid, Option.bind_some, own]
    | _ => exact name.elim

/-- **Nothing is done with a treasury or in its name unless enough of its members agreed to this
    transition.** In any accepted transition, whatever else it does, where an object guarded by the
    treasury program is spent, its accounts are drawn on, or an allowance over them is granted or
    revoked, some of the members its datum lists each signed the transition or approved its plan, and
    together weigh at least the threshold. A member the datum lists twice counts twice; the kit
    refuses such a datum (`checkGroup`).

    `known` says the ledger's program under the guard's reference is the treasury program. -/
theorem treasury_agrees (h : transition c s tx = .accepted a) {place : PredicateTarget} (name : InItsName (seen c s tx a) o place)
    (guard : o.ownership.program = some ref) (known : (knownTo s tx.body a.authorized.published).program ref = some treasury) :
    ∃ d ms n, decodeLedgerCbor o.datum = .ok d ∧ FieldIs d "members" (MembersAre ms) ∧ FieldIs d "threshold" (NatIs n) ∧
      Enough (Agreed (seen c s tx a)) ms n := by
  obtain ⟨judged, datum⟩ := name_judged h name guard
  obtain ⟨ctx, raw, τ, sees, hraw, dec, ok, _, _, res⟩ := ran_sees known judged
  cases datum.symm.trans hraw
  obtain ⟨y, hy, okY⟩ := conforms_field (d := 32) (fs := [("members", membersTy), ("threshold", .u64)]) ok (name := "members") (t := membersTy) (by simp)
  obtain ⟨ms, are⟩ := read_members (d := 29) okY
  obtain ⟨n, z, hz, isN⟩ := read_field (d := 32) (fs := [("members", membersTy), ("threshold", .u64)]) ok (name := "threshold") (t := .u64) (by simp) read_nat
  exact ⟨_, ms, n, dec, ⟨y, hy, are⟩, ⟨z, hz, isN⟩, accepts_treasury sees name hy are hz isN res⟩

/-- **A motion's money goes where it says, all of it.** In any accepted transition that consumes an object
    the motion program guards: either it was carried before it closed, members of enough weight having
    signed the transition or consented to this version of this motion, and every output allocated to it
    belongs to the payee alone and holds all that it held; or it went back in the same way, after it
    closed or with the payee's signature. -/
theorem motion_settles (h : transition c s tx = .accepted a) {i : Nat} (ho : a.authorized.loaded.inputs[i]? = some o)
    (guard : o.ownership.program = some ref) (known : (knownTo s tx.body a.authorized.published).program ref = some motion) :
    ∃ d m, decodeLedgerCbor o.datum = .ok d ∧ Motion.Is m d ∧ MotionSettled (seen c s tx a) i o m := by
  obtain ⟨judged, datum⟩ := name_judged h (place := .input i) ho guard
  obtain ⟨ctx, raw, τ, sees, hraw, dec, ok, small, smallOut, res⟩ := ran_sees known judged
  cases datum.symm.trans hraw
  have ok : conformsAt (32+1) motionDatumTy ctx.targetDatumVal = true := ok
  obtain ⟨y, hy, okY⟩ := conforms_field ok (name := "members") (t := membersTy) (by simp)
  obtain ⟨ms, are⟩ := read_members (d := 29) okY
  obtain ⟨n, hn⟩ := read_field ok (name := "threshold") (t := .u64) (by simp) read_nat
  obtain ⟨p, hp⟩ := read_field ok (name := "payee") (t := .bytes32) (by simp) read_bytes
  obtain ⟨r, hr⟩ := read_field ok (name := "returnTo") (t := .bytes32) (by simp) read_bytes
  obtain ⟨k, hk⟩ := read_field ok (name := "closesMs") (t := .u64) (by simp) read_nat
  have is : Motion.Is ⟨ms, n, p, r, k⟩ ctx.targetDatumVal := ⟨⟨y, hy, are⟩, hn, hp, hr, hk⟩
  exact ⟨_, _, dec, is, accepts_motion sees ho (small o (List.mem_of_getElem? ho)) smallOut is res⟩

end accepted
end TreasuryProgram
end ChronologLedger
