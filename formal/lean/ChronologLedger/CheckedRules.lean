import ChronologLedger.CheckedData

/-!
# The guards of posts and checked vaults, rule by rule

Each helper of `Checked.lean` has its lemma here: what it means that it held, in terms of the transition
the kernel showed the program (`Sees`). At the end, what acceptance says at each place either judges.
-/

namespace ChronologLedger.Bridge

open CRL Build VaultProgram CheckedProgram
open Disputes (Claim)

section rules
variable {t : CheckedTx} {place : PredicateTarget} {ref : Digest32} {ctx : TransitionContext} {red : Ty} {Δ : Scope}

/-- Fields that a program found equal say the same. -/
theorem same_field {α : Type} {P : α → Val → Prop} {x y : Term} {fs gs : List (String × Ty)} {xv yv : Val} {i k : Nat} {name name' : String} {σ τ : Ty} {a b : α} (agrees : Agrees P)
    (hx : Is ctx red Δ x (.record fs) xv) (hy : Is ctx red Δ y (.record gs) yv) (fx : fs[i]? = some (name, σ)) (fy : gs[k]? = some (name', τ))
    (isX : FieldIs xv name (P a)) (isY : FieldIs yv name' (P b)) (h : Holds ctx red Δ (eq (get x i) (get y k))) : a = b := by
  obtain ⟨_, ix, px⟩ := is_field hx fx isX
  obtain ⟨_, iy, py⟩ := is_field hy fy isY
  exact agrees (holds_eq ix iy h) px py

theorem holds_inCase {raw own guard : Term} {n k : Nat} {cs : List (String × Ty)} {tag : String} {σ τ : Ty} {bs : ByteArray} {g : OwnershipGuard} {test : Term → Term}
    (hr : Is ctx red Δ raw σ (.bytes bs)) (ho : Is ctx red Δ own ownershipTy (ownershipView g)) (hg : Is ctx red Δ guard .bytes32 (.bytes ref))
    (case : cs[k]? = some (tag, τ)) (typed : cs.lookup tag = some τ) (h : Holds ctx red Δ (inCase (.variant cs) n k raw own guard test)) :
    Says ref g bs tag fun y => conformsAt 32 τ y = true ∧ ∃ p, Holds ctx red ((τ, y) :: p :: Δ) (test (bound (Δ.length + 1))) := by
  obtain ⟨guarded, h⟩ := holds_and2 h
  obtain ⟨x, dec, ok, h⟩ := holds_decode hr h
  obtain ⟨y, rfl, h⟩ := holds_only is_bound case h
  exact ⟨holds_guardedIn ho hg guarded, y, dec, conforms_case (d := 32) ok typed, _, h⟩

theorem holds_found (s : Sees t place ref ctx) {k : Nat} {tag : String} {τ : Ty} {test : Term → Term}
    (case : [("Carried", Ty.bytes32), ("Data", claimTy), ("Refused", refusedTy), ("Signed", signedTy), ("Step", stepTy)][k]? = some (tag, τ))
    (h : Holds ctx red Δ (found k test)) : ∃ x ∈ t.statements, x.2.typeId = findingType ∧ x.2.signers = [] ∧ ∃ y, decodeLedgerCbor x.2.payload = .ok (variantVal tag y) ∧
      conformsAt 32 τ y = true ∧ ∃ p q r, Holds ctx red ((τ, y) :: p :: q :: r :: Δ) (test (bound (Δ.length + 3))) := by
  obtain ⟨x, hx, r, h⟩ := holds_any is_statements h
  rw [s.statements] at hx
  obtain ⟨st, mem, rfl⟩ := List.mem_map.mp hx
  have inS := is_bound (ctx := ctx) (red := red) (Δ := r :: Δ) (p := (statementTy, statementView st))
  obtain ⟨type, none_, h⟩ := holds_all h
  have type := holds_eq_bytes (is_get (i := 3) (v := .bytes st.2.typeId) inS rfl (by simp [statementView, fields, CborVal.field?])) is_digest type
  have none_ := holds_len (is_get (i := 2) (v := .array (st.2.signers.map .bytes)) inS rfl (by simp [statementView, fields, CborVal.field?, byteStrings])) none_
  obtain ⟨v, dec, ok, h⟩ := holds_decode (is_get (i := 1) (v := .bytes st.2.payload) inS rfl (by simp [statementView, fields, CborVal.field?])) h
  obtain ⟨y, rfl, h⟩ := holds_only is_bound case h
  have typed : List.lookup tag [("Carried", Ty.bytes32), ("Data", claimTy), ("Refused", refusedTy), ("Signed", signedTy), ("Step", stepTy)] = some τ := by
    match k, case with
    | 0, case | 1, case | 2, case | 3, case | 4, case => cases case; rfl
    | k+5, case => simp at case
  exact ⟨st, mem, type, by simpa using none_, y, dec, conforms_case (d := 32) ok typed, _, _, _, h⟩

/-- What `named` found: an object of the list with that id. -/
theorem holds_named {list who : Term} {n : Nat} {os : List VersionedObject} {id : Digest32} {σ : Ty} {test : Term → Term} (hl : Is ctx red Δ list (.vec objectTy n) (.array (os.map objectView)))
    (hw : Is ctx red Δ who σ (.bytes id)) (h : Holds ctx red Δ (named list who test)) :
    ∃ o ∈ os, o.ref.objectId = id ∧ ∃ p, Holds ctx red ((objectTy, objectView o) :: p :: Δ) (test (bound (Δ.length + 1))) := by
  obtain ⟨x, hx, p, h⟩ := holds_any hl h
  obtain ⟨o, mem, rfl⟩ := List.mem_map.mp hx
  obtain ⟨here, h⟩ := holds_and2 h
  exact ⟨o, mem, holds_eq_bytes (is_get (i := 3) is_bound rfl (by shows)) hw.push2 here, p, h⟩

theorem sees_inputs (s : Sees t place ref ctx) : Is ctx red Δ inputs (.vec objectTy 32) (.array (t.loaded.inputs.map objectView)) := s.inputs ▸ is_inputs
theorem sees_refs (s : Sees t place ref ctx) : Is ctx red Δ refs (.vec objectTy 32) (.array (t.loaded.refs.map objectView)) := s.refs ▸ is_refs
theorem sees_self (s : Sees t place ref ctx) : Is ctx red Δ self .bytes32 (.bytes ref) := s.self ▸ is_self

theorem holds_postSays (s : Sees t place ref ctx) {a : Term} {o : VersionedObject} {k : Nat} {tag : String} {τ : Ty} {test : Term → Term} (is : Is ctx red Δ a objectTy (objectView o))
    (case : [("Post", postTy), ("Question", questionTy)][k]? = some (tag, τ)) (h : Holds ctx red Δ (postSays a k test)) :
    Says ref o.ownership o.datum tag fun y => conformsAt 32 τ y = true ∧ ∃ p, Holds ctx red ((τ, y) :: p :: Δ) (test (bound (Δ.length + 1))) :=
  holds_inCase (is_get (i := 0) is rfl (by shows)) (is_get (i := 4) is rfl (by shows)) (sees_self s) case (by
    match k, case with
    | 0, case | 1, case => cases case; rfl
    | k+2, case => simp at case) h

theorem holds_succeeds {o i : Term} {x : VersionedObject} {q : ProposedObject} {n : Nat} (ho : Is ctx red Δ o outputTy (outputView x q)) (hi : Is ctx red Δ i .u64 (.uint n))
    (h : Holds ctx red Δ (succeeds o i)) : q.identity = .successor n := by
  obtain ⟨z, e, next⟩ := holds_only (is_get (i := 4) ho rfl (v := identityView q.identity) (by shows)) (k := 1) (name := "Successor") rfl h
  cases hq : q.identity with
  | successor j =>
    rw [hq] at e
    obtain ⟨_, rfl⟩ := variantVal_inj e
    rw [holds_eq_uint is_bound hi.push next]
  | _ => rw [hq] at e; simp [identityView, variantVal] at e

theorem sees_outputs (s : Sees t place ref ctx) {test : Term → Term} (h : Holds ctx red Δ (any outputs test)) :
    ∃ x ∈ t.loaded.outputs.zip t.body.proposedOutputs, ∃ p, Holds ctx red ((outputTy, outputView x.1 x.2) :: p :: Δ) (test (bound (Δ.length + 1))) := by
  obtain ⟨y, hy, p, h⟩ := holds_any is_outputs h
  rw [s.outputs] at hy
  obtain ⟨x, mem, rfl⟩ := List.mem_map.mp hy
  exact ⟨x, mem, p, h⟩

/-! ## Posts -/

section posts
variable {i q p : Term} {n : Nat} {pv qv : Val} {P : Post} {Q : Question}

theorem holds_ends (s : Sees t place ref ctx) (hi : Is ctx red Δ i .u64 (.uint n)) (h : Holds ctx red Δ (ends i)) : Gone t n := fun x mem next => by
  obtain ⟨p, h⟩ := holds_every is_outputs h (outputView x.1 x.2) (by rw [s.outputs]; exact List.mem_map.mpr ⟨x, mem, rfl⟩)
  have ho := is_bound (ctx := ctx) (red := red) (Δ := p :: Δ) (p := (outputTy, outputView x.1 x.2))
  have h := gives_case okNe (is_get (i := 4) ho rfl (v := variantVal "Successor" (.uint n)) (by simp [outputView, fields, CborVal.field?, next, identityView])) (k := 1)
    (name := "Successor") rfl (by decide) h rfl
  have := fails_eq is_bound (hi.inside [_, _, _]) (holds_not h)
  simp [valEq] at this

theorem holds_shows (s : Sees t place ref ctx) (hi : Is ctx red Δ i .u64 (.uint n)) (hp : Is ctx red Δ p postTy pv) (isP : P.Is pv) (h : Holds ctx red Δ (shows i p)) :
    ∃ x ∈ t.loaded.outputs.zip t.body.proposedOutputs, x.2.identity = .successor n ∧ IsPost ref x.1 P := by
  obtain ⟨x, mem, p', h⟩ := sees_outputs s h
  have ho := is_bound (ctx := ctx) (red := red) (Δ := p' :: Δ) (p := (outputTy, outputView x.1 x.2))
  obtain ⟨g, _, h⟩ := holds_all h
  obtain ⟨guarded, next⟩ := holds_and2 g
  refine ⟨x, mem, holds_succeeds ho hi.push2 next, holds_guardedIn (is_get (i := 6) ho rfl (by shows)) (sees_self s) guarded, ?_⟩
  obtain ⟨y, dec, ok, h⟩ := holds_decode (is_get (i := 1) ho rfl (v := .bytes x.1.datum) (by shows)) h
  obtain ⟨y, rfl, h⟩ := holds_only is_bound (k := 0) (name := "Post") rfl h
  obtain ⟨N, isN⟩ := Post.read (d := 29) (conforms_case (d := 32) ok rfl)
  obtain ⟨_, h⟩ := holds_and2 h
  obtain ⟨away, base, _, claim, _, terms, vault, _⟩ := holds_all h
  have hn := is_bound (ctx := ctx) (red := red) (Δ := (postsDatumTy, variantVal "Post" y) :: (outputTy, outputView x.1 x.2) :: p' :: Δ) (p := (postTy, y))
  have hp := hp.inside [(postTy, y), (postsDatumTy, variantVal "Post" y), (outputTy, outputView x.1 x.2), p']
  obtain rfl : N = P := Post.ext (same_field Away.agrees hn hp rfl rfl isN.1 isP.1 away) (same_field agrees_bytes hn hp rfl rfl isN.2.1 isP.2.1 base)
    (same_field Claim.agrees hn hp rfl rfl isN.2.2.1 isP.2.2.1 claim) (same_field agrees_bytes hn hp rfl rfl isN.2.2.2.1 isP.2.2.2.1 vault)
    (same_field CheckedTerms.agrees hn hp rfl rfl isN.2.2.2.2 isP.2.2.2.2 terms)
  exact ⟨y, dec, isN⟩

theorem holds_passed (s : Sees t place ref ctx) {a b : Term} {n m : Nat} (ha : Is ctx red Δ a .u64 (.uint n)) (hb : Is ctx red Δ b .u64 (.uint m)) (h : Holds ctx red Δ (passed a b)) :
    n + m ≤ t.effectiveTimeMs := by
  obtain ⟨_, e, h⟩ := holds_has (is_add ha hb) h
  split at e
  · cases e
    exact s.now ▸ holds_le is_bound is_now rfl rfl h
  · cases e

theorem holds_idle (s : Sees t place ref ctx) {own : Term} {id : Digest32} (ho : Is ctx red Δ own .bytes32 (.bytes id)) (h : Holds ctx red Δ (idle own)) : ¬ GoneBy t id := by
  rintro ⟨x, mem, y, w, S, dec, ok, isW, tip, post⟩
  obtain ⟨p, h⟩ := holds_every is_outputs h (outputView x.1 x.2) (by rw [s.outputs]; exact List.mem_map.mpr ⟨x, mem, rfl⟩)
  have hx := is_bound (ctx := ctx) (red := red) (Δ := p :: Δ) (p := (outputTy, outputView x.1 x.2))
  obtain ⟨τ, ⟨g, _⟩ | ⟨z, g, h⟩⟩ := gives_matchOpt okNe h
  · obtain ⟨_, bs, hb, none_⟩ := inv_decode_null g
    cases ((is_get (i := 1) hx rfl (v := .bytes x.1.datum) (by shows)) [] _ _ hb).2
    exact none_ _ dec ok
  · obtain ⟨_, bs, hb, ty, e⟩ := inv_decode g
    cases ty
    cases ((is_get (i := 1) hx rfl (v := .bytes x.1.datum) (by shows)) [] _ _ hb).2
    rcases e with e | ⟨z', e, dec', _⟩
    · cases e
    · cases e
      rw [dec] at dec'
      cases Except.ok.inj dec'
      have h := gives_case okNe is_bound (k := 2) (name := "Vault") rfl (by decide) h rfl
      obtain ⟨_, ht, isT⟩ := is_field (i := 6) (is_bound (ctx := ctx) (red := red) (Δ := (checkedDatumTy, variantVal "Vault" y) :: (outputTy, outputView x.1 x.2) :: p :: Δ) (p := (checkedVaultTy, y))) rfl isW.2.2.2.2.2
      rw [tip] at isT
      obtain ⟨z, rfl, isS⟩ := isT
      rcases is_matchOpt okNe ht h with ⟨e, _⟩ | ⟨z', e, h⟩
      · cases e
      · cases e
        obtain ⟨_, i1, e⟩ := is_field (i := 1) (is_bound (ctx := ctx) (red := red) (Δ := (checkedVaultTy, y) :: (checkedDatumTy, variantVal "Vault" y) :: (outputTy, outputView x.1 x.2) :: p :: Δ) (p := (tipTy, z))) rfl isS.2.1
        cases e
        have := fails_eq i1 (ho.inside [_, _, _, _, _]) (holds_not h)
        simp [post, valEq] at this

theorem accepts_settledPost (s : Sees t place ref ctx) {own : Term} {id : Digest32} {since : Nat} (ho : Is ctx red Δ own .bytes32 (.bytes id)) (hi : Is ctx red Δ i .u64 (.uint n))
    (hp : Is ctx red Δ p postTy pv) (isP : P.Is pv) (from_ : FieldIs pv "atMs" (NatIs since)) (h : CRL.Accepts ctx red Δ (settledPost i own p)) : PostGoes t n ref id P since := by
  rcases gives_ite okNe (accepts_rules h) with ⟨late, h⟩ | ⟨_, h⟩
  · obtain ⟨_, at_, rfl⟩ := is_field (i := 0) hp rfl from_
    obtain ⟨_, terms, isT⟩ := is_field (i := 7) hp rfl isP.2.2.2.2
    obtain ⟨_, final, rfl⟩ := is_field (i := 6) terms rfl isT.2.2
    exact .over (holds_ends s hi (holds_and2 h).1) (holds_passed s at_ final late)
  · obtain ⟨no, h⟩ := holds_and2 h
    have no := holds_idle s ho no
    rcases holds_or2 h with h | h
    · exact .struck (holds_ends s hi (holds_and2 h).1) no
    · obtain ⟨_, _, h⟩ := holds_all h
      exact .shown no (holds_shows s hi hp isP h)

theorem holds_answered (s : Sees t place ref ctx) (hq : Is ctx red Δ q questionTy qv) (isQ : Q.Is qv) (hp : Is ctx red Δ p postTy pv) (isP : P.Is pv)
    (h : Holds ctx red Δ (answered q p)) : Answer t P.claim Q.asks := by
  obtain ⟨av, ha, isA⟩ := is_field (i := 0) hq rfl isQ.1
  obtain ⟨cv, hc, isC⟩ := is_field (i := 4) hp rfl isP.2.2.1
  obtain ⟨k, name, σ, y, arm, e, hk, harm, run⟩ := gives_cases okNe ha h
  cases hasks : Q.asks with
  | data => trivial
  | omitted input =>
    rw [hasks] at isA
    obtain ⟨rfl, rfl⟩ := variantVal_inj (e.symm.trans isA)
    match k, hk, harm with
    | 0, hk, _ => simp at hk
    | 2, hk, _ => simp at hk
    | k+3, hk, _ => simp at hk
    | 1, hk, harm =>
      cases hk; cases harm
      obtain ⟨x, mem, type, none_, z, dec, ok, p1, p2, p3, h⟩ := holds_found s (k := 2) rfl run
      obtain ⟨at_, inp, root, rules⟩ := holds_all h
      have hz := is_bound (ctx := ctx) (red := red) (Δ := p1 :: p2 :: p3 :: (Ty.bytes32, CborVal.bytes input) :: Δ) (p := (refusedTy, z))
      have hc := hc.inside [(refusedTy, z), p1, p2, p3, (Ty.bytes32, CborVal.bytes input)]
      obtain ⟨_, r1⟩ := read_field (d := 31) ok (name := "rules") (t := .bytes32) (by simp) read_bytes
      obtain ⟨_, r2⟩ := read_field (d := 31) ok (name := "root") (t := .bytes32) (by simp) read_bytes
      obtain ⟨_, r3⟩ := read_field (d := 31) ok (name := "atMs") (t := .u64) (by simp) read_nat
      obtain ⟨_, r4⟩ := read_field (d := 31) ok (name := "input") (t := .bytes32) (by simp) read_bytes
      refine ⟨x, mem, type, none_, z, dec, ?_, ?_, ?_, ?_⟩
      · exact same_field agrees_bytes hz hc rfl rfl r1 isC.1 rules ▸ r1
      · exact same_field agrees_bytes hz hc rfl rfl r2 isC.2.2.2.1 root ▸ r2
      · exact same_field agrees_nat hz hc rfl rfl r3 isC.2.2.2.2.2.1 at_ ▸ r3
      · obtain ⟨_, i4, e4⟩ := is_field (i := 1) hz rfl r4
        cases e4
        rw [holds_eq_bytes i4 ((is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (Ty.bytes32, CborVal.bytes input))).inside [_, _, _, _]) inp] at r4
        exact r4
  | step j =>
    rw [hasks] at isA
    obtain ⟨rfl, rfl⟩ := variantVal_inj (e.symm.trans isA)
    match k, hk, harm with
    | 0, hk, _ => simp at hk
    | 1, hk, _ => simp at hk
    | k+3, hk, _ => simp at hk
    | 2, hk, harm =>
      cases hk; cases harm
      obtain ⟨x, mem, type, none_, z, dec, ok, p1, p2, p3, h⟩ := holds_found s (k := 4) rfl run
      obtain ⟨claim, index⟩ := holds_all h
      have hz := is_bound (ctx := ctx) (red := red) (Δ := p1 :: p2 :: p3 :: (Ty.u64, CborVal.uint j) :: Δ) (p := (stepTy, z))
      obtain ⟨C, r1⟩ := read_field (d := 31) ok (name := "claim") (t := claimTy) (by simp) (Claim.read (d := 29))
      obtain ⟨_, r2⟩ := read_field (d := 31) ok (name := "index") (t := .u64) (by simp) read_nat
      refine ⟨x, mem, type, none_, z, dec, ?_, ?_⟩
      · obtain ⟨_, i1, e1⟩ := is_field (i := 0) hz rfl r1
        exact Claim.agrees (holds_eq i1 (hc.inside [_, _, _, _, _]) claim) e1 isC ▸ r1
      · obtain ⟨_, i2, e2⟩ := is_field (i := 1) hz rfl r2
        cases e2
        rw [holds_eq_uint i2 ((is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (Ty.u64, CborVal.uint j))).inside [_, _, _, _]) index] at r2
        exact r2

theorem holds_noPosts (s : Sees t place ref ctx) (h : Holds ctx red Δ noPosts) :
    ∀ x ∈ t.loaded.outputs.zip t.body.proposedOutputs, ∀ y, conforms postsDatumTy (variantVal "Post" y) = true → decodeLedgerCbor x.1.datum ≠ .ok (variantVal "Post" y) := by
  intro x mem y ok dec
  obtain ⟨p, h⟩ := holds_every is_outputs h (outputView x.1 x.2) (by rw [s.outputs]; exact List.mem_map.mpr ⟨x, mem, rfl⟩)
  have ho := is_bound (ctx := ctx) (red := red) (Δ := p :: Δ) (p := (outputTy, outputView x.1 x.2))
  obtain ⟨τ, ⟨g, _⟩ | ⟨z, g, h⟩⟩ := gives_matchOpt okNe h
  · obtain ⟨_, bs, hb, none_⟩ := inv_decode_null g
    cases ((is_get (i := 1) ho rfl (v := .bytes x.1.datum) (by shows)) [] _ _ hb).2
    exact none_ _ dec ok
  · obtain ⟨_, bs, hb, ty, e⟩ := inv_decode g
    cases ty
    cases ((is_get (i := 1) ho rfl (v := .bytes x.1.datum) (by shows)) [] _ _ hb).2
    rcases e with e | ⟨z', e, dec', _⟩
    · cases e
    · cases e
      rw [dec] at dec'
      cases Except.ok.inj dec'
      exact no_holds (gives_case okNe is_bound (k := 0) (name := "Post") rfl (by decide) h rfl)

theorem accepts_settledQuestion (s : Sees t place ref ctx) (hq : Is ctx red Δ q questionTy qv) (isQ : Q.Is qv)
    (h : CRL.Accepts ctx red Δ (settledQuestion i q)) : QuestionGoes t ref Q := by
  obtain ⟨_, hpost, e⟩ := is_field (i := 4) hq rfl isQ.2.2
  cases e
  rcases holds_or2 (accepts_rules h) with h | h
  · obtain ⟨o, mem, about, p1, h⟩ := holds_named (sees_refs s) hpost h
    obtain ⟨guarded, y, dec, ok, p2, h⟩ := holds_postSays s is_bound (k := 0) rfl h
    obtain ⟨P, isP⟩ := Post.read (d := 29) ok
    obtain ⟨_, h⟩ := holds_and2 h
    exact .answered o P mem ⟨guarded, y, dec, isP⟩ about (holds_answered s (hq.inside [_, _, _, _]) isQ is_bound isP h)
  rcases holds_or2 h with h | h
  · obtain ⟨o, mem, about, p1, h⟩ := holds_named (sees_inputs s) hpost h
    obtain ⟨guarded, y, dec, ok, p2, h⟩ := holds_postSays s is_bound (k := 0) rfl h
    obtain ⟨P, isP⟩ := Post.read (d := 29) ok
    rcases gives_ite okNe h with ⟨_, h⟩ | ⟨_, h⟩
    · exact .struck o P mem ⟨guarded, y, dec, isP⟩ about (holds_noPosts s (holds_and2 h).2)
    · obtain ⟨data, _⟩ := holds_all h
      obtain ⟨_, ha, isA⟩ := is_field (i := 0) hq rfl isQ.1
      obtain ⟨z, rfl, _⟩ := holds_only (ha.inside [_, _, _, _]) (k := 0) (name := "Data") rfl data
      refine .shown ?_
      cases hasks : Q.asks with
      | data => rfl
      | _ => rw [hasks] at isA; simp [Asks.Is, variantVal] at isA
  · obtain ⟨_, over⟩ := holds_and2 h
    obtain ⟨_, i2, rfl⟩ := is_field (i := 2) hq rfl isQ.2.1
    have := holds_le i2 is_now rfl rfl over
    exact .late (s.now ▸ this)
end posts

/-! ## Making a post -/

theorem holds_vaultIn {raw : Term} {bs : ByteArray} {σ : Ty} {test : Term → Term} (hr : Is ctx red Δ raw σ (.bytes bs)) (h : Holds ctx red Δ (vaultIn raw test)) :
    Reads bs "Vault" fun y => conformsAt 32 checkedVaultTy y = true ∧ ∃ p, Holds ctx red ((checkedVaultTy, y) :: p :: Δ) (test (bound (Δ.length + 1))) := by
  obtain ⟨x, dec, ok, h⟩ := holds_decode hr h
  obtain ⟨y, rfl, h⟩ := holds_only is_bound (k := 2) (name := "Vault") rfl h
  exact ⟨y, dec, conforms_case (d := 32) ok rfl, _, h⟩

theorem opt_some {α : Type} {P : α → Val → Prop} {a : Option α} {x : Val} (h : OptIs P a (someVal x)) : ∃ b, a = some b ∧ P b x := by
  cases a with
  | none => cases h
  | some b => obtain ⟨_, e, p⟩ := h; cases e; exact ⟨b, rfl, p⟩
theorem opt_none {α : Type} {P : α → Val → Prop} {a : Option α} (h : OptIs P a .null) : a = none := by
  cases a with
  | none => rfl
  | some b => obtain ⟨_, e, _⟩ := h; cases e

theorem accepts_posted (s : Sees t place ref ctx) {o p : Term} {pv : Val} {P : Post} (hp : Is ctx red Δ p postTy pv) (isP : P.Is pv)
    (h : CRL.Accepts ctx red Δ (posted o p)) : PostMade t ref P := by
  obtain ⟨r1, r2⟩ := accepts_rules h
  have r2 : Holds ctx red Δ (named refs (get p 8) fun r => vaultIn (get r 0) fun v => all [eq (get v 5) (get p 7), eq (get v 0) (get p 1), eq (get (get v 0) 3) (get (get p 4) 3),
    found 3 fun x => all [eq (get x 0) (get (get v 0) 4), eq (get x 1) (get (get v 0) 0), eq (get x 2) (get (get v 0) 2), eq (get x 3) (get (get p 4) 6), eq (get x 4) (get (get p 4) 5)],
    or2 (has (get v 6) fun s => all [eq (get s 1) (get p 2), eq (get s 2) (get (get p 4) 1), eq (get s 0) (get (get p 4) 2)])
      (named refs (get p 2) fun q => postSays q 0 fun b => all [eq (get b 8) (get p 8), eq (get (get b 4) 6) (get (get p 4) 1), eq (get (get b 4) 7) (get (get p 4) 2)])]) := r2
  obtain ⟨_, hc, isC⟩ := is_field (i := 4) hp rfl isP.2.2.1
  obtain ⟨_, hvid, e⟩ := is_field (i := 8) hp rfl isP.2.2.2.1
  cases e
  constructor
  · intro zero
    obtain ⟨_, _, _, _, _, _, moved⟩ := holds_all r1
    rcases holds_or2 moved with some_ | same
    · obtain ⟨_, i0, rfl⟩ := is_field (i := 0) hc rfl isC.2.2.2.2.2.2.1
      have := holds_lt is_u64 i0 rfl rfl some_
      simp [zero] at this
    · obtain ⟨root, clock⟩ := holds_and2 same
      exact Prod.ext (same_field agrees_bytes hc hc rfl rfl isC.2.1 isC.2.2.2.1 root) (same_field agrees_nat hc hc rfl rfl isC.2.2.1 isC.2.2.2.2.1 clock)
  · obtain ⟨r, mem, about, p1, h⟩ := holds_named (sees_refs s) hvid r2
    have hr := is_bound (ctx := ctx) (red := red) (Δ := p1 :: Δ) (p := (objectTy, objectView r))
    obtain ⟨y, dec, ok, p2, h⟩ := holds_vaultIn (is_get (i := 0) hr rfl (by shows)) h
    obtain ⟨V, isV⟩ := CheckedVault.read (d := 28) ok
    have hv := is_bound (ctx := ctx) (red := red) (Δ := p2 :: (objectTy, objectView r) :: p1 :: Δ) (p := (checkedVaultTy, y))
    have hp' := hp.inside [(checkedVaultTy, y), p2, (objectTy, objectView r), p1]
    have hc' := hc.inside [(checkedVaultTy, y), p2, (objectTy, objectView r), p1]
    obtain ⟨_, away, rules_, _, goes⟩ := holds_all h
    obtain ⟨_, ha, isA⟩ := is_field (i := 0) hv rfl isV.1
    have same : V.away = P.away := same_field Away.agrees hv hp' rfl rfl isV.1 isP.1 away
    refine ⟨r, mem, V, ⟨y, dec, isV⟩, about, same, (congrArg Away.rules same).symm.trans (same_field agrees_bytes ha hc' rfl rfl isA.2.2.2.1 isC.1 rules_), ?_⟩
    rcases holds_or2 goes with h | h
    · obtain ⟨_, ht, isT⟩ := is_field (i := 6) hv rfl isV.2.2.2.2.2
      obtain ⟨z, rfl, h⟩ := holds_has ht h
      obtain ⟨S, tip, isS⟩ := opt_some isT
      obtain ⟨post, root, clock⟩ := holds_all h
      have hs := is_bound (ctx := ctx) (red := red) (Δ := (checkedVaultTy, y) :: p2 :: (objectTy, objectView r) :: p1 :: Δ) (p := (tipTy, z))
      exact .inl ⟨S, tip, same_field agrees_bytes hs hp'.push rfl rfl isS.2.1 isP.2.1 post, same_field agrees_bytes hs hc'.push rfl rfl isS.2.2.1 isC.2.1 root,
        same_field agrees_nat hs hc'.push rfl rfl isS.1 isC.2.2.1 clock⟩
    · obtain ⟨_, hbase, e⟩ := is_field (i := 2) hp' rfl isP.2.1
      cases e
      obtain ⟨q, memq, base, p3, h⟩ := holds_named (sees_refs s) hbase h
      obtain ⟨guarded, z, dec, ok, p4, h⟩ := holds_postSays s is_bound (k := 0) rfl h
      obtain ⟨B, isB⟩ := Post.read (d := 29) ok
      obtain ⟨vault, root, clock⟩ := holds_all h
      have hb := is_bound (ctx := ctx) (red := red) (Δ := p4 :: (objectTy, objectView q) :: p3 :: (checkedVaultTy, y) :: p2 :: (objectTy, objectView r) :: p1 :: Δ) (p := (postTy, z))
      have hp'' := hp'.inside [(postTy, z), p4, (objectTy, objectView q), p3]
      have hc'' := hc'.inside [(postTy, z), p4, (objectTy, objectView q), p3]
      obtain ⟨_, hbc, isBC⟩ := is_field (i := 4) hb rfl isB.2.2.1
      exact .inr ⟨q, memq, B, ⟨guarded, z, dec, isB⟩, base, same_field agrees_bytes hb hp'' rfl rfl isB.2.2.2.1 isP.2.2.2.1 vault,
        same_field agrees_bytes hbc hc'' rfl rfl isBC.2.2.2.1 isC.2.1 root, same_field agrees_nat hbc hc'' rfl rfl isBC.2.2.2.2.1 isC.2.2.1 clock⟩

/-- The output is the next version of an input that passes `test`. -/
theorem holds_next (s : Sees t place ref ctx) {a : Term} {o : VersionedObject} {q : ProposedObject} {test : Term → Term} (ho : Is ctx red Δ a outputTy (outputView o q))
    (h : Holds ctx red Δ (cases (get a 4) (only 2 1 fun j => has (at_ inputs j) test))) :
    ∃ j own p, q.identity = .successor j ∧ t.loaded.inputs[j]? = some own ∧ Holds ctx red ((objectTy, objectView own) :: p :: Δ) (test (bound (Δ.length + 1))) := by
  obtain ⟨x, e, h⟩ := holds_only (is_get (i := 4) ho rfl (v := identityView q.identity) (by shows)) (k := 1) (name := "Successor") rfl h
  cases hq : q.identity with
  | successor j =>
    rw [hq] at e
    obtain ⟨_, rfl⟩ := variantVal_inj e
    obtain ⟨y, e, h⟩ := holds_has (is_at is_inputs is_bound) h
    rw [s.inputs, List.getElem?_map] at e
    cases hown : t.loaded.inputs[j]? with
    | none => rw [hown] at e; cases e
    | some own => rw [hown] at e; cases e; exact ⟨j, own, _, rfl, hown, h⟩
  | _ => rw [hq] at e; simp [identityView, variantVal] at e

/-! ## The vault -/

section vault
variable {a own v w x : Term} {vv wv : Val} {V W : CheckedVault} {vault : Digest32} {postsRef notesRef : Digest32}

theorem holds_vaultSays (s : Sees t place ref ctx) {raw own : Term} {bs : ByteArray} {g : OwnershipGuard} {k : Nat} {tag : String} {σ τ : Ty} {test : Term → Term}
    (hr : Is ctx red Δ raw σ (.bytes bs)) (ho : Is ctx red Δ own ownershipTy (ownershipView g))
    (case : [("Deposit", depositTy), ("Exit", checkedExitTy), ("Vault", checkedVaultTy)][k]? = some (tag, τ)) (h : Holds ctx red Δ (vaultSays raw own k test)) :
    Says ref g bs tag fun y => conformsAt 32 τ y = true ∧ ∃ p, Holds ctx red ((τ, y) :: p :: Δ) (test (bound (Δ.length + 1))) :=
  holds_inCase hr ho (sees_self s) case (by
    match k, case with
    | 0, case | 1, case | 2, case => cases case; rfl
    | k+3, case => simp at case) h

theorem accepts_checkedOpened (s : Sees t place ref ctx) {o : VersionedObject} {q : ProposedObject} (ho : Is ctx red Δ a outputTy (outputView o q)) (hv : Is ctx red Δ v checkedVaultTy vv)
    (isV : V.Is vv) (h : CRL.Accepts ctx red Δ (CheckedProgram.opened a v)) : CheckedOpened t ref q V := by
  have h : Holds ctx red Δ _ := accepts_rules h
  obtain ⟨_, how⟩ := holds_and2 h
  rcases holds_or2 how with h | h
  · obtain ⟨j, own, p, next, hown, h⟩ := holds_next s ho h
    have inO := is_bound (ctx := ctx) (red := red) (Δ := p :: Δ) (p := (objectTy, objectView own))
    obtain ⟨guarded, y, dec, _⟩ := holds_vaultSays s (is_get (i := 0) inO rfl (by shows)) (is_get (i := 4) inO rfl (by shows)) (k := 2) rfl h
    exact .inr ⟨j, own, next, hown, guarded, y, dec, trivial⟩
  · obtain ⟨fresh, _, _, tip, _⟩ := holds_all h
    obtain ⟨_, ht, isT⟩ := is_field (i := 6) hv rfl isV.2.2.2.2.2
    cases holds_isNone ht tip
    exact .inl ⟨holds_isFresh ho fresh, opt_none isT⟩

theorem holds_inTip (s : Sees t place ref ctx) (hv : Is ctx red Δ v checkedVaultTy vv) (isV : V.Is vv) {test : Term → Term} (h : Holds ctx red Δ (inTip v test)) :
    ∃ S u, V.tip = some S ∧ OfTip t place V S u ∧ Holds ctx red ((importTy, importView t.sources u) :: Δ) (test (get (bound Δ.length) 3)) := by
  obtain ⟨one, h⟩ := holds_and2 h
  obtain ⟨x, e, h⟩ := holds_has (is_at is_imports is_u64) h
  have len : ctx.imports.length = 1 := holds_len is_imports one
  rw [s.imports, List.length_map, List.length_eq_one_iff] at len
  obtain ⟨u, hu⟩ := len
  have ex : x = importView t.sources u := by
    rw [s.imports, hu] at e
    simpa [someVal] using e.symm
  subst ex
  obtain ⟨here, log, domain, tip, h⟩ := holds_all h
  have hx := is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (importTy, importView t.sources u))
  have acts : u.target = place := by
    have := holds_eq (is_get (i := 7) hx rfl (v := targetView u.target) (by shows)) is_target here
    rw [s.target] at this
    exact targetView_eq (d := 31) this
  obtain ⟨_, ha, isA⟩ := is_field (i := 0) hv.push rfl isV.1
  obtain ⟨_, il, e⟩ := is_field (i := 2) ha rfl isA.2.2.1
  cases e
  obtain ⟨_, id, e⟩ := is_field (i := 0) ha rfl isA.1
  cases e
  obtain ⟨_, ht, isT⟩ := is_field (i := 6) hv.push rfl isV.2.2.2.2.2
  obtain ⟨z, rfl, tip⟩ := holds_has ht tip
  obtain ⟨S, isS', isS⟩ := opt_some isT
  obtain ⟨root, through⟩ := holds_and2 tip
  have hs := is_bound (ctx := ctx) (red := red) (Δ := (importTy, importView t.sources u) :: Δ) (p := (tipTy, z))
  obtain ⟨_, i2, e⟩ := is_field (i := 2) hs rfl isS.2.2.1
  cases e
  obtain ⟨_, i3, e⟩ := is_field (i := 3) hs rfl isS.2.2.2
  cases e
  exact ⟨S, u, isS', ⟨⟨hu, acts⟩, holds_eq_bytes (is_get (i := 5) hx rfl (by shows)) il log, holds_eq_bytes (is_get (i := 4) hx rfl (by shows)) id domain,
    (holds_eq_bytes i2 (is_get (i := 6) hx.push rfl (by shows)) root).symm, (holds_eq_uint i3 (is_get (i := 8) hx.push rfl (by shows)) through).symm⟩, h⟩

theorem holds_moves (s : Sees t place ref ctx) (ho : Is ctx red Δ own .bytes32 (.bytes vault)) (hv : Is ctx red Δ v checkedVaultTy vv) (isV : V.Is vv)
    (hw : Is ctx red Δ w checkedVaultTy wv) (isW : W.Is wv) (h : Holds ctx red Δ (moves postsRef own v w)) : CheckedMoves t postsRef vault V W := by
  obtain ⟨_, h⟩ := holds_and2 h
  obtain ⟨_, vtip, isVT⟩ := is_field (i := 6) hv rfl isV.2.2.2.2.2
  obtain ⟨_, wtip, isWT⟩ := is_field (i := 6) hw rfl isW.2.2.2.2.2
  rcases holds_or2 h with h | h
  · obtain ⟨new, by_, h⟩ := holds_all h
    have h : Holds ctx red Δ (all [eq (get w 0) (get v 0), eq (get w 1) (get v 1), eq (get w 2) (get v 2), eq (get w 3) (get v 3), eq (get w 4) (get v 4), eq (get w 5) (get v 5),
      has (get w 6) fun s => all [eq (get s 1) (digest noPost), near (get s 3), near (get s 0)]]) := h
    obtain ⟨h0, h1, h2, h3, _, h5, h6⟩ := holds_all h
    cases holds_isNone vtip new
    obtain ⟨z, rfl, h6⟩ := holds_has wtip h6
    obtain ⟨S, eS, isS⟩ := opt_some isWT
    obtain ⟨post, _⟩ := holds_and2 h6
    obtain ⟨_, i1, e⟩ := is_field (i := 1) (is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (tipTy, z))) rfl isS.2.1
    cases e
    obtain ⟨_, i3, e⟩ := is_field (i := 3) hv rfl isV.2.2.2.1
    cases e
    obtain rfl : W = { V with tip := some S } := CheckedVault.ext (same_field Away.agrees hw hv rfl rfl isW.1 isV.1 h0) (same_field agrees_bytes hw hv rfl rfl isW.2.1 isV.2.1 h1)
      (same_field (agrees_opt agrees_nat) hw hv rfl rfl isW.2.2.1 isV.2.2.1 h2) (same_field agrees_bytes hw hv rfl rfl isW.2.2.2.1 isV.2.2.2.1 h3)
      (same_field CheckedTerms.agrees hw hv rfl rfl isW.2.2.2.2.1 isV.2.2.2.2.1 h5) eS
    exact .begins S (opt_none isVT) (holds_eq_bytes i1 is_digest post) (s.signers ▸ holds_signedBy i3 by_)
  rcases holds_or2 h with h | h
  · obtain ⟨x, hx, p1, h⟩ := holds_any (sees_inputs s) h
    obtain ⟨r, mem, rfl⟩ := List.mem_map.mp hx
    have hr := is_bound (ctx := ctx) (red := red) (Δ := p1 :: Δ) (p := (objectTy, objectView r))
    obtain ⟨guarded, y, dec, ok, p2, h⟩ := holds_inCase (is_get (i := 0) hr rfl (by shows)) (is_get (i := 4) hr rfl (by shows)) is_digest (k := 0) (cs := [("Post", postTy), ("Question", questionTy)]) rfl rfl h
    obtain ⟨P, isP⟩ := Post.read (d := 29) ok
    have hq := is_bound (ctx := ctx) (red := red) (Δ := p2 :: (objectTy, objectView r) :: p1 :: Δ) (p := (postTy, y))
    have hr' := hr.inside [(postTy, y), p2]
    have hv' := hv.inside [(postTy, y), p2, (objectTy, objectView r), p1]
    have hw' := hw.inside [(postTy, y), p2, (objectTy, objectView r), p1]
    obtain ⟨about, terms, late, away, last, h⟩ := holds_all h
    obtain ⟨since, from_⟩ := read_field (d := 31) ok (name := "atMs") (t := .u64) (by simp) read_nat
    obtain ⟨_, at_, rfl⟩ := is_field (i := 0) hq rfl from_
    obtain ⟨_, vterms, isVTerms⟩ := is_field (i := 5) hv' rfl isV.2.2.2.2.1
    obtain ⟨_, final, rfl⟩ := is_field (i := 6) vterms rfl isVTerms.2.2
    obtain ⟨_, i8, e⟩ := is_field (i := 8) hq rfl isP.2.2.2.1
    cases e
    obtain ⟨z, rfl, post⟩ := holds_has (vtip.inside [_, _, _, _]) last
    obtain ⟨S, eS, isS⟩ := opt_some isVT
    obtain ⟨_, hc, isC⟩ := is_field (i := 4) hq rfl isP.2.2.1
    have h := holds_all (ts := [_, _, _, _, _, _, _]) h
    obtain ⟨h0, h1, _, h3, _, h5, h6⟩ := h
    obtain ⟨_, c7, e⟩ := is_field (i := 7) hc rfl isC.2.2.2.2.1
    cases e
    obtain ⟨_, c6, e⟩ := is_field (i := 6) hc rfl isC.2.2.2.1
    cases e
    obtain ⟨_, c5, e⟩ := is_field (i := 5) hc rfl isC.2.2.2.2.2.1
    cases e
    obtain ⟨z', e, same⟩ := holds_is (wtip.inside [_, _, _, _]) (is_record (fs := [("clockMs", .u64), ("post", .bytes32), ("root", .bytes32), ("throughMs", .u64)]) (ts := [_, _, _, _]) (vs := [_, _, _, _])
      ⟨⟨_, c7⟩, ⟨_, is_get (i := 3) (v := .bytes r.ref.objectId) hr' rfl (by shows)⟩, ⟨_, c6⟩, ⟨_, c5⟩, trivial⟩) h6
    subst e
    obtain ⟨S', eS', isS'⟩ := opt_some isWT
    have eT : S' = ⟨P.claim.toMs, r.ref.objectId, P.claim.to, P.claim.throughMs⟩ := Tip.agrees same isS' ⟨⟨_, by simp [fields, CborVal.field?], rfl⟩, ⟨_, by simp [fields, CborVal.field?], rfl⟩,
      ⟨_, by simp [fields, CborVal.field?], rfl⟩, ⟨_, by simp [fields, CborVal.field?], rfl⟩⟩
    have e : W = { V with closing := W.closing, tip := some ⟨P.claim.toMs, r.ref.objectId, P.claim.to, P.claim.throughMs⟩ } := CheckedVault.ext (same_field Away.agrees hw' hv' rfl rfl isW.1 isV.1 h0)
      (same_field agrees_bytes hw' hv' rfl rfl isW.2.1 isV.2.1 h1) rfl (same_field agrees_bytes hw' hv' rfl rfl isW.2.2.2.1 isV.2.2.2.1 h3)
      (same_field CheckedTerms.agrees hw' hv' rfl rfl isW.2.2.2.2.1 isV.2.2.2.2.1 h5) (eS'.trans (congrArg some eT))
    rw [e]
    exact .stands r P S _ since ⟨guarded, y, dec, from_⟩ (same_field CheckedTerms.agrees hq hv' rfl rfl isP.2.2.2.2 isV.2.2.2.2.1 terms) (holds_passed s at_ final late) mem ⟨guarded, y, dec, isP⟩ (holds_eq_bytes i8 (ho.inside [_, _, _, _]) about) (same_field Away.agrees hq hv' rfl rfl isP.1 isV.1 away) eS
      (same_field agrees_bytes is_bound hq.push rfl rfl isS.2.1 isP.2.1 post)
  obtain ⟨new, _, h, _⟩ := holds_all h
  have h := holds_all (ts := [_, _, _, _, _, _, _]) h
  obtain ⟨h0, h1, h2, h3, _, h5, h6⟩ := h
  obtain ⟨_, vc, isVC⟩ := is_field (i := 2) hv rfl isV.2.2.1
  obtain ⟨_, wc, isWC⟩ := is_field (i := 2) hw rfl isW.2.2.1
  cases holds_isNone vc new
  obtain ⟨z, rfl, _⟩ := holds_has wc h2
  obtain ⟨n, eN, _⟩ := opt_some isWC
  obtain rfl : W = { V with closing := some n } := CheckedVault.ext (same_field Away.agrees hw hv rfl rfl isW.1 isV.1 h0) (same_field agrees_bytes hw hv rfl rfl isW.2.1 isV.2.1 h1)
    eN (same_field agrees_bytes hw hv rfl rfl isW.2.2.2.1 isV.2.2.2.1 h3) (same_field CheckedTerms.agrees hw hv rfl rfl isW.2.2.2.2.1 isV.2.2.2.2.1 h5)
    (same_field (agrees_opt Tip.agrees) hw hv rfl rfl isW.2.2.2.2.2 isV.2.2.2.2.2 h6)
  exact .closes n (opt_none isVC)

/-- What a vault becomes by a handover. -/
theorem holds_checkedFollows {h : Term} {H : Handover} {hv' : Val} (hh : Is ctx red Δ h handoverTy hv') (isH : H.Is hv') (says : HandsOver t.statements t.effectiveTimeMs vault V.away.trust V.away.era H)
    (hv : Is ctx red Δ v checkedVaultTy vv) (isV : V.Is vv) (hw : Is ctx red Δ w checkedVaultTy wv) (isW : W.Is wv) (g : Holds ctx red Δ (CheckedProgram.follows h v w)) :
    CheckedMoves t postsRef vault V W := by
  obtain ⟨_, g⟩ := holds_and2 g
  have g := holds_all (ts := [_, _, _, _, _, _, _]) g
  obtain ⟨g0, g1, g2, g3, _, g5, g6⟩ := g
  obtain ⟨a0, a1, a2, a3, a4⟩ := holds_all (ts := [_, _, _, _, _]) g0
  obtain ⟨_, hva, isVA⟩ := is_field (i := 0) hv rfl isV.1
  obtain ⟨_, hwa, isWA⟩ := is_field (i := 0) hw rfl isW.1
  obtain ⟨_, now, e⟩ := is_field (i := 1) hh rfl isH.2.1
  cases e
  obtain ⟨_, to, e⟩ := is_field (i := 4) hh rfl isH.2.2.2.2
  cases e
  obtain ⟨_, era, e⟩ := is_field (i := 1) hwa rfl isWA.2.1
  cases e
  obtain ⟨_, trust, e⟩ := is_field (i := 4) hwa rfl isWA.2.2.2.2
  cases e
  have grown : W.away.era = V.away.era + 1 := by
    obtain ⟨z, e, same⟩ := holds_is (is_add now is_u64) era a1
    split at e
    · cases e
      have := agrees_nat same rfl rfl
      rw [← this, says.now]
      rfl
    · cases e
  have away : W.away = { V.away with trust := H.to, era := V.away.era + 1 } := Away.ext (same_field agrees_bytes hwa hva rfl rfl isWA.1 isVA.1 a0) grown
    (same_field agrees_bytes hwa hva rfl rfl isWA.2.2.1 isVA.2.2.1 a2) (same_field agrees_bytes hwa hva rfl rfl isWA.2.2.2.1 isVA.2.2.2.1 a3) (holds_eq_bytes trust to a4)
  have e : W = { V with away := { V.away with trust := H.to, era := V.away.era + 1 } } := CheckedVault.ext away (same_field agrees_bytes hw hv rfl rfl isW.2.1 isV.2.1 g1)
    (same_field (agrees_opt agrees_nat) hw hv rfl rfl isW.2.2.1 isV.2.2.1 g2) (same_field agrees_bytes hw hv rfl rfl isW.2.2.2.1 isV.2.2.2.1 g3)
    (same_field CheckedTerms.agrees hw hv rfl rfl isW.2.2.2.2.1 isV.2.2.2.2.1 g5) (same_field (agrees_opt Tip.agrees) hw hv rfl rfl isW.2.2.2.2.2 isV.2.2.2.2.2 g6)
  rw [e]
  exact .follows H says

theorem accepts_checkedBecomes (s : Sees t place ref ctx) {i own : Term} {test : Term → Term} {n : Nat} {o : VersionedObject} (hi : Is ctx red Δ i .u64 (.uint n)) (hown : t.loaded.inputs[n]? = some o)
    (ho : Is ctx red Δ own objectTy (objectView o)) (h : CRL.Accepts ctx red Δ (becomes i own test)) :
    Becomes t n fun own x => own = o ∧ ∃ y W, x = variantVal "Vault" y ∧ CheckedVault.Is W y ∧ ∃ (Δ' : Scope) (w : Term), Is ctx red (Δ' ++ Δ) w checkedVaultTy y ∧ Holds ctx red (Δ' ++ Δ) (test w) := by
  have h : Holds ctx red Δ (any outputs fun x => all [succeeds x i, eq (get x 6) (get own 4), has (decode checkedDatumTy (get x 1)) fun e => cases e (only 3 2 test)]) := accepts_rules h
  obtain ⟨x, mem, p, h⟩ := sees_outputs s h
  have hx := is_bound (ctx := ctx) (red := red) (Δ := p :: Δ) (p := (outputTy, outputView x.1 x.2))
  obtain ⟨next, same, h⟩ := holds_all h
  refine ⟨o, x.1, x.2, hown, mem, holds_succeeds hx hi.push2 next, fun r k b g => ?_, ?_⟩
  · have := holds_eq (is_get (i := 6) hx rfl (v := ownershipView x.1.ownership) (by shows)) (is_get (i := 4) ho.push2 rfl (v := ownershipView o.ownership) (by shows)) same
    rw [g] at this
    exact ownership_same (d := 30) this
  · obtain ⟨y, dec, ok, h⟩ := holds_decode (is_get (i := 1) hx rfl (v := .bytes x.1.datum) (by shows)) h
    obtain ⟨y, rfl, h⟩ := holds_only is_bound (k := 2) (name := "Vault") rfl h
    obtain ⟨W, isW⟩ := CheckedVault.read (d := 28) (conforms_case (d := 32) ok rfl)
    exact ⟨_, dec, rfl, y, W, rfl, isW, [_, _, _, _], _, is_bound, h⟩

/-- What a consumed vault becomes: `Becomes` with a move. -/
theorem accepts_vaultMoves (s : Sees t place ref ctx) {i own v : Term} {n : Nat} {o : VersionedObject} (hi : Is ctx red Δ i .u64 (.uint n)) (hown : t.loaded.inputs[n]? = some o)
    (ho : Is ctx red Δ own objectTy (objectView o)) (hv : Is ctx red Δ v checkedVaultTy vv) (isV : V.Is vv)
    (h : CRL.Accepts ctx red Δ (handover (get own 3) (get (get v 0) 4) (get (get v 0) 1) (CheckedProgram.becomes i own fun w => moves postsRef (get own 3) v w) fun h => becomes i own (CheckedProgram.follows h v))) :
    Becomes t n fun own x => ∃ y W, x = variantVal "Vault" y ∧ CheckedVault.Is W y ∧ CheckedMoves t postsRef own.ref.objectId V W := by
  obtain ⟨_, hva, isVA⟩ := is_field (i := 0) hv rfl isV.1
  obtain ⟨_, trust, e⟩ := is_field (i := 4) hva rfl isVA.2.2.2.2
  cases e
  obtain ⟨_, era, e⟩ := is_field (i := 1) hva rfl isVA.2.1
  cases e
  have me : Is ctx red Δ (get own 3) .bytes32 (.bytes o.ref.objectId) := is_get (i := 3) ho rfl (by shows)
  rcases accepts_handover s me trust era h with h | ⟨H, z, isH, says, h⟩
  · obtain ⟨own', o', q, hown', mem, next, same, x, dec, rfl, y, W, e, isW, Δ', w, hw, h⟩ := accepts_checkedBecomes s hi hown ho h
    exact ⟨own', o', q, hown', mem, next, same, x, dec, y, W, e, isW, holds_moves s (me.inside Δ') (hv.inside Δ') isV hw isW h⟩
  · obtain ⟨own', o', q, hown', mem, next, same, x, dec, rfl, y, W, e, isW, Δ', w, hw, h⟩ := accepts_checkedBecomes s hi.push hown ho.push h
    exact ⟨own', o', q, hown', mem, next, same, x, dec, y, W, e, isW,
      holds_checkedFollows ((is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (handoverTy, z))).inside Δ') isH says (hv.push.inside Δ') isV hw isW h⟩

/-! ## Payouts -/

theorem holds_closed (s : Sees t place ref ctx) (hv : Is ctx red Δ v checkedVaultTy vv) (isV : V.Is vv) (h : Holds ctx red Δ (closed v)) : V.Closed t.effectiveTimeMs := by
  obtain ⟨_, hc, isC⟩ := is_field (i := 2) hv rfl isV.2.2.1
  obtain ⟨z, rfl, h⟩ := holds_has hc h
  obtain ⟨c, e, rfl⟩ := opt_some isC
  obtain ⟨_, ht, isT⟩ := is_field (i := 5) hv.push rfl isV.2.2.2.2.1
  obtain ⟨_, i4, rfl⟩ := is_field (i := 4) ht rfl isT.2.1
  obtain ⟨_, e', h⟩ := holds_has (is_add is_bound i4) h
  split at e'
  · cases e'
    exact ⟨c, e, s.now ▸ holds_le is_bound is_now rfl rfl h⟩
  · cases e'

theorem accepts_checkedPays (s : Sees t place ref ctx) (pairs : t.loaded.outputs.length = t.body.proposedOutputs.length) {k : AccountKey}
    (small : withdrawnFrom t.body.withdrawals k < 2 ^ 256) (hv : Is ctx red Δ v checkedVaultTy vv) (isV : V.Is vv)
    (hi : Is ctx red Δ own .bytes32 (.bytes vault)) (ha : Is ctx red Δ a accountTy (accountView t k)) (h : CRL.Accepts ctx red Δ (pays notesRef v own a)) :
    ∃ S u, V.tip = some S ∧ OfTip t place V S u ∧ CheckedBacked t notesRef ref vault V (withdrawnFrom t.body.withdrawals k) u := by
  obtain ⟨_, _, r3⟩ := accepts_rules h
  have taken := is_get (i := 5) ha rfl (v := amountBytes (withdrawnFrom t.body.withdrawals k)) (by shows)
  obtain ⟨_, claim, e⟩ := is_field (i := 1) hv rfl isV.2.1
  cases e
  obtain ⟨_, terms, isT⟩ := is_field (i := 5) hv rfl isV.2.2.2.2.1
  obtain ⟨_, asset, e⟩ := is_field (i := 2) terms rfl isT.1
  cases e
  have nat : asNat (amountBytes (withdrawnFrom t.body.withdrawals k)) = some (withdrawnFrom t.body.withdrawals k) := by
    rw [amountBytes, asNat_u256, Nat.mod_eq_of_lt small]
  have gets : ∀ {Δ' : Scope} {who : Term} {id : PrincipalId}, Is ctx red (Δ' ++ Δ) who .bytes32 (.bytes id) → Holds ctx red (Δ' ++ Δ) (le (get a 5) (paidTo who (get (get v 5) 2))) →
      withdrawnFrom t.body.withdrawals k ≤ paidOut t.loaded.outputs id V.terms.asset := fun {Δ' who id} hw h => by
    obtain ⟨_, _, p, q, gx, gy, ex, ey, le⟩ := holds_le_of h
    cases (taken.inside Δ').gives gx
    rw [nat] at ex
    cases ex
    obtain ⟨m, hm, le'⟩ := paidTo_le s pairs hw (asset.inside Δ') gy
    rw [hm] at ey
    cases ey
    omega
  rcases holds_or2 r3 with h | h
  · obtain ⟨S, u, tip, of, h⟩ := holds_inTip s hv isV h
    have hx := is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (importTy, importView t.sources u))
    obtain ⟨o, row, h⟩ := holds_objectIn hx h
    have inO := is_bound (ctx := ctx) (red := red) (Δ := (importTy, importView t.sources u) :: Δ) (p := (rowObjectTy, rowObject o))
    obtain ⟨guarded, y, dec, ok, p1, h⟩ := holds_vaultSays s (is_get (i := 0) (v := .bytes o.datum) inO rfl (by simp [rowObject, fields, CborVal.field?]))
      (is_get (i := 4) (v := ownershipView o.ownership) inO rfl (by simp [rowObject, fields, CborVal.field?])) (k := 1) rfl h
    obtain ⟨m, isM⟩ := CheckedExit.read (d := 29) ok
    have inM := is_bound (ctx := ctx) (red := red) (Δ := p1 :: (rowObjectTy, rowObject o) :: (importTy, importView t.sources u) :: Δ) (p := (checkedExitTy, y))
    obtain ⟨e3, e1, e0, h⟩ := holds_all h
    obtain ⟨_, i0, n0⟩ := is_field (i := 0) inM rfl isM.1
    obtain ⟨_, i1, e⟩ := is_field (i := 1) inM rfl isM.2.1
    cases e
    obtain ⟨_, i2, n2⟩ := is_field (i := 2) inM rfl isM.2.2.1
    obtain ⟨_, i3, e⟩ := is_field (i := 3) inM rfl isM.2.2.2
    cases e
    refine ⟨S, u, tip, of, .exit o m row ⟨guarded, y, dec, isM⟩ ⟨holds_eq_bytes i3 (hi.inside [_, _, _, _]) e3, holds_eq_bytes i1 (claim.inside [_, _, _, _]) e1, ?_⟩ ?_⟩
    · exact agrees_amount (holds_eq i0 (taken.inside [_, _, _, _]) e0) n0 ⟨_, rfl, by simpa [amountBytes, asNat] using nat⟩
    · obtain ⟨j, name, σ, z, arm, e, hj, harm, run⟩ := gives_cases okNe i2 h
      match j, hj, harm with
      | 0, hj, harm =>
        cases hj; cases harm
        cases hto : m.to with
        | ticket id => rw [hto] at n2; exact absurd (e.symm.trans n2) (by simp [variantVal])
        | account who =>
          rw [hto] at n2
          obtain ⟨_, rfl⟩ := variantVal_inj (e.symm.trans n2)
          exact gets (Δ' := [_, _, _, _, _]) is_bound (holds_and2 run).2
      | 1, hj, harm =>
        cases hj; cases harm
        cases hto : m.to with
        | account id => rw [hto] at n2; exact absurd (e.symm.trans n2) (by simp [variantVal])
        | ticket id =>
          rw [hto] at n2
          obtain ⟨_, rfl⟩ := variantVal_inj (e.symm.trans n2)
          obtain ⟨one, h⟩ := holds_and2 run
          have len := holds_len is_inputs one
          rw [s.inputs, List.length_map] at len
          obtain ⟨i, only_⟩ := List.length_eq_one_iff.mp len
          obtain ⟨w, e, h⟩ := holds_has (is_at is_inputs is_u64) h
          have : w = objectView i := by
            rw [s.inputs, only_] at e
            simpa [someVal] using e.symm
          subst this
          obtain ⟨is, h⟩ := holds_and2 h
          have inI := is_bound (ctx := ctx) (red := red) (Δ := (Ty.bytes32, CborVal.bytes id) :: (checkedExitTy, y) :: p1 :: (rowObjectTy, rowObject o) :: (importTy, importView t.sources u) :: Δ)
            (p := (objectTy, objectView i))
          obtain ⟨guarded, w, dec, ok, p2, h⟩ := holds_inCase (is_get (i := 0) inI rfl (by shows)) (is_get (i := 4) inI rfl (by shows)) is_digest (k := 1)
            (cs := [("Request", requestTy), ("Ticket", ticketTy)]) rfl rfl h
          obtain ⟨T, isT⟩ := Ticket.read (d := 30) ok
          obtain ⟨of, h⟩ := holds_and2 h
          have inT := is_bound (ctx := ctx) (red := red) (Δ := p2 :: (objectTy, objectView i) :: (Ty.bytes32, CborVal.bytes id) :: (checkedExitTy, y) :: p1 :: (rowObjectTy, rowObject o) ::
            (importTy, importView t.sources u) :: Δ) (p := (ticketTy, w))
          obtain ⟨_, t0, e⟩ := is_field (i := 0) inT rfl isT.1
          cases e
          obtain ⟨_, t1, e⟩ := is_field (i := 1) inT rfl isT.2
          cases e
          exact ⟨i, T, only_, holds_eq_bytes (is_get (i := 3) inI rfl (by shows)) is_bound.push is, ⟨guarded, w, dec, isT⟩, holds_eq_bytes t1 (hi.inside [_, _, _, _, _, _, _, _]) of,
            gets (Δ' := [_, _, _, _, _, _, _, _]) t0 h⟩
      | j+2, hj, _ => simp at hj
  obtain ⟨over, h⟩ := holds_and2 h
  have over := holds_closed s hv isV over
  rcases holds_or2 h with h | h
  · obtain ⟨S, u, tip, of, h⟩ := holds_inTip s hv isV h
    obtain ⟨_, h⟩ := holds_and2 h
    exact ⟨S, u, tip, of, .claim over (holds_claimed s small claim.push ha.push is_bound h)⟩
  · obtain ⟨one, h⟩ := holds_and2 h
    have len := holds_len is_inputs one
    rw [s.inputs, List.length_map] at len
    obtain ⟨o, only_⟩ := List.length_eq_one_iff.mp len
    obtain ⟨w, e, h⟩ := holds_has (is_at is_inputs is_u64) h
    have : w = objectView o := by
      rw [s.inputs, only_] at e
      simpa [someVal] using e.symm
    subst this
    have inO := is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (objectTy, objectView o))
    obtain ⟨guarded, y, dec, ok, p1, h⟩ := holds_vaultSays s (is_get (i := 0) inO rfl (by shows)) (is_get (i := 4) inO rfl (by shows)) (k := 0) rfl h
    obtain ⟨m, isM⟩ := Deposit.read (d := 30) ok
    have inM := is_bound (ctx := ctx) (red := red) (Δ := p1 :: (objectTy, objectView o) :: Δ) (p := (depositTy, y))
    obtain ⟨e3, e0, enough, h⟩ := holds_all h
    obtain ⟨_, i0, n0⟩ := is_field (i := 0) inM rfl isM.1
    obtain ⟨_, i1, e⟩ := is_field (i := 1) inM rfl isM.2.1
    cases e
    obtain ⟨_, i3, e⟩ := is_field (i := 3) inM rfl isM.2.2.2
    cases e
    obtain ⟨S, u, tip, of, h⟩ := holds_inTip s (hv.inside [_, _, _]) isV h
    have hx := is_bound (ctx := ctx) (red := red) (Δ := (depositTy, y) :: p1 :: (objectTy, objectView o) :: Δ) (p := (importTy, importView t.sources u))
    obtain ⟨w, e, h⟩ := holds_only (is_get (i := 3) hx rfl (v := rowView u.carried.row) (by shows)) (k := 2) (name := "Unused") rfl h
    cases hr : u.carried.row with
    | unused act iid =>
      rw [hr] at e
      obtain ⟨_, rfl⟩ := variantVal_inj e
      obtain ⟨actor, unused_⟩ := holds_and2 h
      have inU := is_bound (ctx := ctx) (red := red) (Δ := (importTy, importView t.sources u) :: (depositTy, y) :: p1 :: (objectTy, objectView o) :: Δ)
        (p := (.record [("actor", .bytes32), ("importId", .bytes32)], fields [("actor", .bytes act), ("importId", .bytes iid)]))
      have who := holds_eq_bytes (is_get (i := 0) inU rfl (by simp [fields, CborVal.field?] <;> rfl)) (claim.inside [_, _, _, _, _]) actor
      obtain ⟨w, g, e⟩ := holds_eq_gives (is_get (i := 1) (v := .bytes iid) inU rfl (by simp [fields, CborVal.field?])) unused_
      obtain ⟨i, rfl, named⟩ := gives_objectImportId s (is_get (i := 3) (v := .bytes o.ref.objectId) (inO.inside [_, _, _, _]) rfl (by shows)) g
      have := agrees_bytes e rfl rfl
      subst this
      exact ⟨S, u, tip, of, .deposit over o m iid only_ ⟨guarded, y, dec, isM⟩ ⟨holds_eq_bytes i3 (hi.inside [_, _, _]) e3,
        agrees_amount (holds_eq i0 (taken.inside [_, _, _]) e0) n0 ⟨_, rfl, by simpa [amountBytes, asNat] using nat⟩, gets (Δ' := [_, _, _]) i1 enough⟩ (by rw [hr, who]) named⟩
    | _ => rw [hr] at e; simp [rowView, variantVal] at e
end vault

/-! ## Acceptance, at each place -/

section accepts
variable {τ : Ty}

theorem _root_.ChronologLedger.CRL.Is.as {a : Term} {x y : Val} (h : Is ctx red Δ a τ x) (e : x = y) : Is ctx red Δ a τ y := e ▸ h

/-- **Consuming** a post or a question. -/
theorem posts_input {notesRef : Digest32} {i : Nat} {own : VersionedObject} (hown : t.loaded.inputs[i]? = some own) (ok : conforms postsDatumTy ctx.targetDatumVal = true)
    (h : Res ctx unitTy [unitTy, postsDatumTy] [ctx.redeemerVal, ctx.targetDatumVal] (posts notesRef 2) τ (.done .accept)) (s : Sees t (.input i) ref ctx) :
    (∃ y P since, ctx.targetDatumVal = variantVal "Post" y ∧ Post.Is P y ∧ FieldIs y "atMs" (NatIs since) ∧ PostGoes t i ref own.ref.objectId P since) ∨
    ∃ y Q, ctx.targetDatumVal = variantVal "Question" y ∧ Question.Is Q y ∧ QuestionGoes t ref Q := by
  have h : CRL.Accepts ctx unitTy [(unitTy, ctx.redeemerVal), (postsDatumTy, ctx.targetDatumVal)] (posts notesRef) := ⟨_, h⟩
  have hd : Is ctx unitTy [(unitTy, ctx.redeemerVal), (postsDatumTy, ctx.targetDatumVal)] (bound 0) postsDatumTy ctx.targetDatumVal :=
    (is_bound (Δ := []) (p := (postsDatumTy, ctx.targetDatumVal))).push
  have it := is_target (ctx := ctx) (red := unitTy) (Δ := [(unitTy, ctx.redeemerVal), (postsDatumTy, ctx.targetDatumVal)])
  rw [s.target] at it
  have h := gives_case doneNe it (k := 1) rfl (by decide) h rfl
  have hi := is_bound (ctx := ctx) (red := unitTy) (Δ := [(unitTy, ctx.redeemerVal), (postsDatumTy, ctx.targetDatumVal)]) (p := (.u64, .uint i))
  rcases is_matchOpt doneNe (is_at is_inputs hi) h with ⟨_, h⟩ | ⟨x, ex, h⟩
  · exact (no_reject h).elim
  rw [s.inputs, List.getElem?_map, hown] at ex
  cases ex
  obtain ⟨k, name, σ, y, arm, e, hk, harm, run⟩ := gives_cases doneNe (hd.push2 (p := (objectTy, objectView own)) (q := (.u64, .uint i))) h
  rw [e] at ok ⊢
  match k, hk, harm with
  | 0, hk, harm =>
    cases hk; cases harm
    obtain ⟨P, isP⟩ := Post.read (d := 29) (conforms_case (d := 32) ok rfl)
    obtain ⟨since, from_⟩ := read_field (d := 31) (conforms_case (d := 32) ok rfl) (name := "atMs") (t := .u64) (by simp) read_nat
    exact .inl ⟨y, P, since, rfl, isP, from_, accepts_settledPost s (is_get (i := 3) is_bound' rfl (by shows)) hi.push2 is_bound isP from_ run⟩
  | 1, hk, harm =>
    cases hk; cases harm
    obtain ⟨Q, isQ⟩ := Question.read (d := 29) (conforms_case (d := 32) ok rfl)
    exact .inr ⟨y, Q, rfl, isQ, accepts_settledQuestion s is_bound isQ run⟩
  | k+2, hk, _ => simp at hk

/-- **Making** a post: new, or the next version of one. -/
theorem posts_output {notesRef : Digest32} (ok : conforms postsDatumTy ctx.targetDatumVal = true)
    (h : Res ctx unitTy [unitTy, postsDatumTy] [ctx.redeemerVal, ctx.targetDatumVal] (posts notesRef 2) τ (.done .accept)) {i : Nat} (s : Sees t (.output i) ref ctx) :
    ∃ o q, (t.loaded.outputs.zip t.body.proposedOutputs)[i]? = some (o, q) ∧ ∀ y, ctx.targetDatumVal = variantVal "Post" y →
      ((∀ j, q.identity ≠ .successor j) ∧ ∃ P, Post.Is P y ∧ PostMade t ref P) ∨ Continues t ref q "Post" := by
  have h : CRL.Accepts ctx unitTy [(unitTy, ctx.redeemerVal), (postsDatumTy, ctx.targetDatumVal)] (posts notesRef) := ⟨_, h⟩
  have hd : Is ctx unitTy [(unitTy, ctx.redeemerVal), (postsDatumTy, ctx.targetDatumVal)] (bound 0) postsDatumTy ctx.targetDatumVal :=
    (is_bound (Δ := []) (p := (postsDatumTy, ctx.targetDatumVal))).push
  have it := is_target (ctx := ctx) (red := unitTy) (Δ := [(unitTy, ctx.redeemerVal), (postsDatumTy, ctx.targetDatumVal)])
  rw [s.target] at it
  have h := gives_case doneNe it (k := 2) rfl (by decide) h rfl
  have hi := is_bound (ctx := ctx) (red := unitTy) (Δ := [(unitTy, ctx.redeemerVal), (postsDatumTy, ctx.targetDatumVal)]) (p := (.u64, .uint i))
  rcases is_matchOpt doneNe (is_at is_outputs hi) h with ⟨_, h⟩ | ⟨x, ex, h⟩
  · exact (no_reject h).elim
  rw [s.outputs, List.getElem?_map] at ex
  cases ho : (t.loaded.outputs.zip t.body.proposedOutputs)[i]? with
  | none => rw [ho] at ex; cases ex
  | some p =>
    obtain ⟨o, q⟩ := p
    rw [ho] at ex
    cases ex
    refine ⟨o, q, rfl, fun y e => ?_⟩
    have hd := hd.push2 (p := (outputTy, outputView o q)) (q := (.u64, .uint i))
    have hd := hd.as e
    rw [e] at ok
    have hO := is_bound (ctx := ctx) (red := unitTy) (p := (outputTy, outputView o q)) (Δ := [(.u64, .uint i), (unitTy, ctx.redeemerVal), (postsDatumTy, ctx.targetDatumVal)])
    have run := gives_case doneNe hd (k := 0) rfl (by decide) h rfl
    obtain ⟨P, isP⟩ := Post.read (d := 29) (conforms_case (d := 32) ok rfl)
    rcases gives_ite doneNe run with ⟨fresh, h⟩ | ⟨_, h⟩
    · exact .inl ⟨holds_isFresh hO.push fresh, P, isP, accepts_posted s is_bound isP h⟩
    · obtain ⟨j, own, p, next, hown, h⟩ := holds_next s hO.push (accepts_rules h)
      obtain ⟨guarded, z, dec, _⟩ := holds_postSays s is_bound (k := 0) rfl h
      exact .inr ⟨j, own, next, hown, guarded, z, dec, trivial⟩

section vault
variable {notesRef postsRef : Digest32} (ok : conforms checkedDatumTy ctx.targetDatumVal = true)
  (h : Res ctx unitTy [unitTy, checkedDatumTy] [ctx.redeemerVal, ctx.targetDatumVal] (checkedVault notesRef postsRef 2) τ (.done .accept))
include ok h

/-- **Consuming** a vault: it goes on, changed as `CheckedMoves` allows. -/
theorem checked_input {i : Nat} (s : Sees t (.input i) ref ctx) {y : Val} (e : ctx.targetDatumVal = variantVal "Vault" y) :
    ∃ V, CheckedVault.Is V y ∧ Becomes t i fun own x => ∃ y W, x = variantVal "Vault" y ∧ CheckedVault.Is W y ∧ CheckedMoves t postsRef own.ref.objectId V W := by
  have h : CRL.Accepts ctx unitTy [(unitTy, ctx.redeemerVal), (checkedDatumTy, ctx.targetDatumVal)] (checkedVault notesRef postsRef) := ⟨_, h⟩
  have hd : Is ctx unitTy [(unitTy, ctx.redeemerVal), (checkedDatumTy, ctx.targetDatumVal)] (bound 0) checkedDatumTy ctx.targetDatumVal :=
    (is_bound (Δ := []) (p := (checkedDatumTy, ctx.targetDatumVal))).push
  have it := is_target (ctx := ctx) (red := unitTy) (Δ := [(unitTy, ctx.redeemerVal), (checkedDatumTy, ctx.targetDatumVal)])
  rw [s.target] at it
  have h := gives_case doneNe it (k := 1) rfl (by decide) h rfl
  have hi := is_bound (ctx := ctx) (red := unitTy) (Δ := [(unitTy, ctx.redeemerVal), (checkedDatumTy, ctx.targetDatumVal)]) (p := (.u64, .uint i))
  rcases is_matchOpt doneNe (is_at is_inputs hi) h with ⟨_, h⟩ | ⟨x, ex, h⟩
  · exact (no_reject h).elim
  rw [s.inputs, List.getElem?_map] at ex
  cases ho : t.loaded.inputs[i]? with
  | none => rw [ho] at ex; cases ex
  | some o =>
    rw [ho] at ex
    cases ex
    have hd := hd.push2 (p := (objectTy, objectView o)) (q := (.u64, .uint i))
    have hd := hd.as e
    rw [e] at ok
    have run := gives_case doneNe hd (k := 2) rfl (by decide) h rfl
    obtain ⟨V, isV⟩ := CheckedVault.read (d := 28) (conforms_case (d := 32) ok rfl)
    exact ⟨V, isV, accepts_vaultMoves s hi.push2 ho is_bound' is_bound isV run⟩

/-- **Making** a vault. -/
theorem checked_output {i : Nat} (s : Sees t (.output i) ref ctx) {y : Val} (e : ctx.targetDatumVal = variantVal "Vault" y) :
    ∃ o q V, (t.loaded.outputs.zip t.body.proposedOutputs)[i]? = some (o, q) ∧ CheckedVault.Is V y ∧ CheckedOpened t ref q V := by
  have h : CRL.Accepts ctx unitTy [(unitTy, ctx.redeemerVal), (checkedDatumTy, ctx.targetDatumVal)] (checkedVault notesRef postsRef) := ⟨_, h⟩
  have hd : Is ctx unitTy [(unitTy, ctx.redeemerVal), (checkedDatumTy, ctx.targetDatumVal)] (bound 0) checkedDatumTy ctx.targetDatumVal :=
    (is_bound (Δ := []) (p := (checkedDatumTy, ctx.targetDatumVal))).push
  have it := is_target (ctx := ctx) (red := unitTy) (Δ := [(unitTy, ctx.redeemerVal), (checkedDatumTy, ctx.targetDatumVal)])
  rw [s.target] at it
  have h := gives_case doneNe it (k := 2) rfl (by decide) h rfl
  have hi := is_bound (ctx := ctx) (red := unitTy) (Δ := [(unitTy, ctx.redeemerVal), (checkedDatumTy, ctx.targetDatumVal)]) (p := (.u64, .uint i))
  rcases is_matchOpt doneNe (is_at is_outputs hi) h with ⟨_, h⟩ | ⟨x, ex, h⟩
  · exact (no_reject h).elim
  rw [s.outputs, List.getElem?_map] at ex
  cases ho : (t.loaded.outputs.zip t.body.proposedOutputs)[i]? with
  | none => rw [ho] at ex; cases ex
  | some p =>
    obtain ⟨o, q⟩ := p
    rw [ho] at ex
    cases ex
    have hd := hd.push2 (p := (outputTy, outputView o q)) (q := (.u64, .uint i))
    have hd := hd.as e
    rw [e] at ok
    have run := gives_case doneNe hd (k := 2) rfl (by decide) h rfl
    obtain ⟨V, isV⟩ := CheckedVault.read (d := 28) (conforms_case (d := 32) ok rfl)
    exact ⟨o, q, V, rfl, isV, accepts_checkedOpened s is_bound' is_bound isV run⟩

/-- **Withdrawing** from an account the guard answers for: only a vault's, and only on its last state. -/
theorem checked_withdrawal {i : Nat} (s : Sees t (.withdrawal i) ref ctx) (pairs : t.loaded.outputs.length = t.body.proposedOutputs.length)
    (small : ∀ k, withdrawnFrom t.body.withdrawals k < 2 ^ 256) :
    ∃ k o V y S u, (touchedAccounts t.body)[i]? = some k ∧ owningObject t.loaded k.1 = some o ∧ ctx.targetDatumVal = variantVal "Vault" y ∧ CheckedVault.Is V y ∧
      V.tip = some S ∧ OfTip t (.withdrawal i) V S u ∧ CheckedBacked t notesRef ref o.ref.objectId V (withdrawnFrom t.body.withdrawals k) u := by
  have h : CRL.Accepts ctx unitTy [(unitTy, ctx.redeemerVal), (checkedDatumTy, ctx.targetDatumVal)] (checkedVault notesRef postsRef) := ⟨_, h⟩
  have hd : Is ctx unitTy [(unitTy, ctx.redeemerVal), (checkedDatumTy, ctx.targetDatumVal)] (bound 0) checkedDatumTy ctx.targetDatumVal :=
    (is_bound (Δ := []) (p := (checkedDatumTy, ctx.targetDatumVal))).push
  have it := is_target (ctx := ctx) (red := unitTy) (Δ := [(unitTy, ctx.redeemerVal), (checkedDatumTy, ctx.targetDatumVal)])
  rw [s.target] at it
  have h := gives_case doneNe it (k := 5) rfl (by decide) h rfl
  have hi := is_bound (ctx := ctx) (red := unitTy) (Δ := [(unitTy, ctx.redeemerVal), (checkedDatumTy, ctx.targetDatumVal)]) (p := (.u64, .uint i))
  rcases is_matchOpt doneNe (is_at is_accounts hi) h with ⟨_, h⟩ | ⟨x, ex, h⟩
  · exact (no_reject h).elim
  rw [s.accounts, List.getElem?_map] at ex
  cases hk : (touchedAccounts t.body)[i]? with
  | none => rw [hk] at ex; cases ex
  | some a =>
    rw [hk] at ex
    cases ex
    have hA := is_bound (ctx := ctx) (red := unitTy) (p := (accountTy, accountView t a))
      (Δ := [(.u64, .uint i), (unitTy, ctx.redeemerVal), (checkedDatumTy, ctx.targetDatumVal)])
    rcases is_matchOpt doneNe (is_get (i := 1) hA rfl (v := optVal (fun o : VersionedObject => .bytes o.ref.objectId) (owningObject t.loaded a.1)) (by shows)) h
      with ⟨_, h⟩ | ⟨x, ex, h⟩
    · exact (no_reject h).elim
    cases ho : owningObject t.loaded a.1 with
    | none => rw [ho] at ex; cases ex
    | some o =>
      rw [ho] at ex
      cases ex
      have hd := hd.inside [(Ty.bytes32, CborVal.bytes o.ref.objectId), (accountTy, accountView t a), (Ty.u64, CborVal.uint i)]
      have hO := is_bound (ctx := ctx) (red := unitTy) (p := (.bytes32, .bytes o.ref.objectId))
        (Δ := [(accountTy, accountView t a), (.u64, .uint i), (unitTy, ctx.redeemerVal), (checkedDatumTy, ctx.targetDatumVal)])
      obtain ⟨k, name, σ, y, arm, e, hk', harm, run⟩ := gives_cases doneNe hd h
      match k, hk', harm with
      | 0, _, harm | 1, _, harm => cases harm; exact (no_reject run).elim
      | 2, hk', harm =>
        cases hk'; cases harm
        rw [e] at ok
        obtain ⟨V, isV⟩ := CheckedVault.read (d := 28) (conforms_case (d := 32) ok rfl)
        obtain ⟨S, u, tip, of, backed⟩ := accepts_checkedPays s pairs (small a) is_bound isV hO.push hA.push2 run
        exact ⟨a, o, V, y, S, u, rfl, ho, e, isV, tip, of, backed⟩
      | k+3, hk', _ => simp at hk'
end vault
end accepts

end rules

end ChronologLedger.Bridge
