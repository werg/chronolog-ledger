import ChronologLedger.VaultData

/-!
# The vault's guard, rule by rule

Each helper of `Vault.lean` has its lemma here: what it means that it held, in terms of the transition
the kernel showed the program (`Sees`). `VaultProofs.lean` puts them into accepted transitions.
-/

namespace ChronologLedger.Bridge

open CRL Build VaultProgram

/-- What the guard, under the reference `ref`, sees when it judges `place` in the transition `t`. -/
structure Sees (t : CheckedTx) (place : PredicateTarget) (ref : Digest32) (ctx : TransitionContext) : Prop where
  target : ctx.target = targetView place
  self : ctx.programRef = ref
  now : ctx.effectiveTimeMs = t.effectiveTimeMs
  small : t.effectiveTimeMs < 2 ^ 64
  signers : ctx.signers = t.body.requiredSigners
  logId : ctx.logId = t.body.logId
  domain : ctx.domainIdHash = hashText t.body.domainId
  inputs : ctx.inputs = t.loaded.inputs.map objectView
  refs : ctx.refInputs = t.loaded.refs.map objectView
  outputs : ctx.outputs = (t.loaded.outputs.zip t.body.proposedOutputs).map fun (o, q) => outputView o q
  deltas : ctx.resourceDeltas = t.body.resourceDeltas.map deltaView
  imports : ctx.imports = t.imports.map (importView t.sources)
  accounts : ctx.accounts = (touchedAccounts t.body).map (accountView t)
  caps : ctx.caps = t.caps
  statements : ctx.statements = t.statements.map statementView
  plan : planId t.body = .ok ctx.planId

/-! ## What the guard says of other ledgers -/

/-- The state an import is from. -/
def Noted.of (u : ImportUse) : Noted := ⟨u.carried.attestation.domainStateRoot, u.carried.attestation.executedThroughMs⟩

/-- `u` is of the ledger `p` names. -/
def OfLedger (p : Peer) (u : ImportUse) : Prop :=
  u.carried.attestation.logId = p.log ∧ hashText u.carried.attestation.domainId = p.domain

/-- `p` believes `u`: it is of that ledger, and from the very state in which the committee last changed,
    or signed later by the committee believed now (one the log's authority names, if `p` names none). -/
def Believed (sources : List ImportSource) (p : Peer) (u : ImportUse) : Prop := OfLedger p u ∧
  (p.base = some (Noted.of u) ∨
    (∀ c, p.trust = some c → u.carried.attestation.committeeConfigHash = c) ∧
    (p.trust = none → u.carried.configured sources = true) ∧
    ∀ s, p.base = some s → s.throughMs < u.carried.attestation.executedThroughMs)

/-- `u` shows, on the other ledger, the next handover by the committee `p` believes, which itself signed
    the state it is in, and `q` is `p` after it. -/
def HandedOver (sources : List ImportSource) (ref : Digest32) (p : Peer) (u : ImportUse) (q : Peer) : Prop :=
  Believed sources p u ∧ ∃ o m, u.carried.row = .object o ∧ IsHandover ref o m ∧ p.trust = some m.old ∧
    u.carried.attestation.committeeConfigHash = m.old ∧ m.era = p.era ∧
    q = { p with trust := some m.new, era := p.era + 1, base := some (Noted.of u) }

/-- The transition's one import is `u`, for the predicate judging `place` to act on. -/
def ActsOn (t : CheckedTx) (place : PredicateTarget) (u : ImportUse) : Prop := t.imports = [u] ∧ u.target = place

/-- When closing has run out. -/
def Vault.ends (v : Vault) (c : Closing) : Nat := c.sinceMs + v.waitMs

/-- `u` is from a later state than the one shown. -/
def Later (was : Closing) (u : ImportUse) : Prop := ∀ s, was.state = some s → s.throughMs < u.carried.attestation.executedThroughMs

/-- What closing becomes once `u` was shown: the vault is open again if the other ledger has moved since
    closing began, and is closing with the state of `u` otherwise. -/
def AfterShowing (was : Closing) (u : ImportUse) (after : Option Closing) : Prop :=
  (after = none ∧ Later was u ∧ was.sinceMs ≤ u.carried.attestation.executedThroughMs) ∨ after = some ⟨was.sinceMs, some (Noted.of u)⟩

/-- Who may start closing: the payer of a deposit into it, on the state the vault noted last; or who
    holds a claim there, on the state that shows it. -/
def MayClose (t : CheckedTx) (place : PredicateTarget) (ref vault : Digest32) (v : Vault) (c : Closing) : Prop :=
  (t.imports = [] ∧ c.state = v.away.base ∧ ∃ o ∈ t.loaded.refs, ∃ m, IsDeposit ref o m ∧ m.vault = vault ∧ m.payer ∈ t.body.requiredSigners) ∨
  ∃ u, ActsOn t place u ∧ Believed t.sources v.away u ∧ c.state = some (Noted.of u) ∧
    ∃ k n, u.carried.row = .account k n ∧ k.2 = v.claim ∧ k.1 ∈ t.body.requiredSigners

/-- Every way a vault with the terms `v` changes. -/
inductive VaultMoves (t : CheckedTx) (place : PredicateTarget) (ref vault : Digest32) (v : Vault) : Vault → Prop
  /-- Closing starts, about now. -/
  | close (c : Closing) (isOpen : v.closing = none) (about : t.effectiveTimeMs ≤ c.sinceMs + 600000 ∧ c.sinceMs ≤ t.effectiveTimeMs + 600000)
      (may : MayClose t place ref vault v c) : VaultMoves t place ref vault v { v with closing := some c }
  /-- A later state replaces the one shown. -/
  | shown (was : Closing) (u : ImportUse) (after : Option Closing) (isClosing : v.closing = some was) (early : t.effectiveTimeMs < v.ends was)
      (acts : ActsOn t place u) (believed : Believed t.sources v.away u) (later : Later was u) (to : AfterShowing was u after) :
      VaultMoves t place ref vault v { v with closing := after }
  /-- It follows a handover; while closing, in the state shown or a later one. -/
  | handover (u : ImportUse) (q : Peer) (after : Option Closing) (acts : ActsOn t place u) (handed : HandedOver t.sources ref v.away u q)
      (closing : (v.closing = none ∧ after = none) ∨ ∃ was, v.closing = some was ∧ t.effectiveTimeMs < v.ends was ∧
        (was.state = some (Noted.of u) ∨ Later was u) ∧ AfterShowing was u after) :
      VaultMoves t place ref vault v { v with away := q, closing := after }

/-! ## Views -/

/-- A field of what the kernel shows. -/
macro "shows" : tactic => `(tactic| simp [objectView, outputView, accountView, importView, entryView, deltaView, fields, CborVal.field?] <;> rfl)

def rowObject (o : VersionedObject) : Val := fields [
  ("datumBytes", .bytes o.datum), ("datumHash", .bytes (sha256 o.datum)), ("hasCapability", .bool o.capability.isSome),
  ("objectId", .bytes o.ref.objectId), ("ownership", ownershipView o.ownership),
  ("resources", .array (o.resources.map entryView)), ("version", .uint o.ref.version)]
def rowObjectTy : Ty := .record [("datumBytes", .bytes 4096), ("datumHash", .bytes32), ("hasCapability", .bool),
  ("objectId", .bytes32), ("ownership", ownershipTy), ("resources", .vec resourceTy 16), ("version", .u64)]

def Noted.val (s : Noted) : Val := fields [("root", .bytes s.root), ("throughMs", .uint s.throughMs)]
theorem Noted.val_is (s : Noted) : s.Is s.val := ⟨⟨_, by simp [Noted.val, fields, CborVal.field?], rfl⟩, ⟨_, by simp [Noted.val, fields, CborVal.field?], rfl⟩⟩

theorem variantVal_inj {a b : String} {x y : Val} (h : variantVal a x = variantVal b y) : a = b ∧ x = y := by
  simpa [variantVal] using h

theorem targetView_eq {d : Nat} {p q : PredicateTarget} (h : valEq (d+2) (targetView p) (targetView q) = true) : p = q := by
  cases p <;> cases q <;> simp [targetView, variantVal, valEq] at h ⊢ <;> exact h

section rules
variable {t : CheckedTx} {place : PredicateTarget} {ref : Digest32} {ctx : TransitionContext} {red : Ty} {Δ : Scope}

theorem is_field {a : Term} {fs : List (String × Ty)} {x : Val} {i : Nat} {name : String} {τ : Ty} {Q : Val → Prop}
    (h : Is ctx red Δ a (.record fs) x) (field : fs[i]? = some (name, τ)) (val : FieldIs x name Q) : ∃ v, Is ctx red Δ (get a i) τ v ∧ Q v := by
  obtain ⟨v, hv, q⟩ := val
  exact ⟨v, is_get h field hv, q⟩

/-! ## Guarded objects -/

theorem holds_guardedIn {own guard : Term} {g : OwnershipGuard} (ho : Is ctx red Δ own ownershipTy (ownershipView g))
    (hg : Is ctx red Δ guard .bytes32 (.bytes ref)) (h : Holds ctx red Δ (guardedIn own guard)) : GuardedBy ref g := by
  obtain ⟨x, e, h⟩ := holds_only ho (k := 1) (name := "OwnedByPredicate") rfl h
  cases g with
  | ownedByPredicate r d check =>
    obtain ⟨_, rfl⟩ := variantVal_inj e
    obtain ⟨same, checked⟩ := holds_and2 h
    have r' := holds_eq_bytes (is_get is_bound rfl (by shows)) hg.push same
    have c' := (is_get (v := .bool check) (name := "checkOnInit") is_bound rfl (by shows)).gives checked
    simp only [CborVal.bool.injEq] at c'
    exact ⟨d, by rw [← r', ← c']⟩
  | _ => simp [ownershipView, variantVal] at e

theorem guarded_passes {own guard : Term} {g : OwnershipGuard} (ho : Is ctx red Δ own ownershipTy (ownershipView g))
    (hg : Is ctx red Δ guard .bytes32 (.bytes ref)) (is : GuardedBy ref g) : ¬ Fails ctx red Δ (guardedIn own guard) := fun h => by
  obtain ⟨d, rfl⟩ := is
  obtain ⟨k, name, σ, x, arm, e, hk, harm, run⟩ := gives_cases okNe ho h
  obtain ⟨rfl, rfl⟩ := variantVal_inj e
  match k, hk with
  | 0, hk => simp at hk
  | 2, hk => simp at hk
  | 3, hk => simp at hk
  | k+4, hk => simp at hk
  | 1, hk =>
    cases hk
    cases harm
    rcases fails_and2 run with f | ⟨_, f⟩
    · have := fails_eq (is_get is_bound rfl (by shows)) hg.push f
      simp [valEq] at this
    · have := (is_get (v := .bool true) (name := "checkOnInit") is_bound rfl (by shows)).gives f
      simp at this

/-- What `says` found: the datum, of its case's type, passes the test. -/
theorem holds_says {raw own guard : Term} {k : Nat} {tag : String} {σ τ : Ty} {bs : ByteArray} {g : OwnershipGuard} {test : Term → Term}
    (hr : Is ctx red Δ raw σ (.bytes bs)) (ho : Is ctx red Δ own ownershipTy (ownershipView g)) (hg : Is ctx red Δ guard .bytes32 (.bytes ref))
    (case : [("Deposit", depositTy), ("Exit", exitTy), ("Handover", handoverTy), ("Peer", peerTy), ("Vault", vaultTy)][k]? = some (tag, τ))
    (h : Holds ctx red Δ (says raw own k guard test)) :
    Says ref g bs tag fun y => conformsAt 32 τ y = true ∧ ∃ p, Holds ctx red ((τ, y) :: p :: Δ) (test (bound (Δ.length + 1))) := by
  obtain ⟨guarded, h⟩ := holds_and2 h
  obtain ⟨x, dec, ok, h⟩ := holds_decode hr h
  obtain ⟨y, rfl, h⟩ := holds_only is_bound case h
  refine ⟨holds_guardedIn ho hg guarded, y, dec, ?_, ⟨_, h⟩⟩
  have typed : List.lookup tag [("Deposit", depositTy), ("Exit", exitTy), ("Handover", handoverTy), ("Peer", peerTy), ("Vault", vaultTy)] = some τ := by
    match k, case with
    | 0, case | 1, case | 2, case | 3, case | 4, case => cases case; rfl
    | k+5, case => simp at case
  exact conforms_case (d := 32) ok typed

theorem holds_objectSays (s : Sees t place ref ctx) {a : Term} {o : VersionedObject} {k : Nat} {tag : String} {τ : Ty} {test : Term → Term}
    (is : Is ctx red Δ a objectTy (objectView o))
    (case : [("Deposit", depositTy), ("Exit", exitTy), ("Handover", handoverTy), ("Peer", peerTy), ("Vault", vaultTy)][k]? = some (tag, τ))
    (h : Holds ctx red Δ (objectSays a k test)) :
    Says ref o.ownership o.datum tag fun y => conformsAt 32 τ y = true ∧ ∃ p, Holds ctx red ((τ, y) :: p :: Δ) (test (bound (Δ.length + 1))) :=
  holds_says (is_get is rfl (by shows)) (is_get is rfl (by shows)) (s.self ▸ is_self) case h

theorem holds_rowSays (s : Sees t place ref ctx) {a : Term} {o : VersionedObject} {k : Nat} {tag : String} {τ : Ty} {test : Term → Term}
    (is : Is ctx red Δ a rowObjectTy (rowObject o))
    (case : [("Deposit", depositTy), ("Exit", exitTy), ("Handover", handoverTy), ("Peer", peerTy), ("Vault", vaultTy)][k]? = some (tag, τ))
    (h : Holds ctx red Δ (objectSays a k test)) :
    Says ref o.ownership o.datum tag fun y => conformsAt 32 τ y = true ∧ ∃ p, Holds ctx red ((τ, y) :: p :: Δ) (test (bound (Δ.length + 1))) :=
  holds_says (is_get is rfl (by simp [rowObject, fields, CborVal.field?])) (is_get is rfl (by simp [rowObject, fields, CborVal.field?]))
    (s.self ▸ is_self) case h

/-! ## The import -/

theorem holds_theImport (s : Sees t place ref ctx) {test : Term → Term} (h : Holds ctx red Δ (theImport test)) :
    ∃ u, ActsOn t place u ∧ Holds ctx red ((importTy, importView t.sources u) :: Δ) (test (bound Δ.length)) := by
  obtain ⟨one, h⟩ := holds_and2 h
  obtain ⟨x, e, h⟩ := holds_has (is_at is_imports is_u64) h
  obtain ⟨here, h⟩ := holds_and2 h
  have len : ctx.imports.length = 1 := holds_len is_imports one
  rw [s.imports, List.length_map, List.length_eq_one_iff] at len
  obtain ⟨u, hu⟩ := len
  have ex : x = importView t.sources u := by
    rw [s.imports, hu] at e
    simpa [someVal] using e.symm
  subst ex
  refine ⟨u, ⟨hu, ?_⟩, h⟩
  have := holds_eq (is_get is_bound rfl (v := targetView u.target) (by shows)) is_target here
  rw [s.target] at this
  exact targetView_eq (d := 31) this

section import_
variable {x p : Term} {u : ImportUse} {pv : Val} {P : Peer}

theorem is_stateOf (hx : Is ctx red Δ x importTy (importView t.sources u)) : Is ctx red Δ (stateOf x) stateTy (Noted.of u).val :=
  is_record (ts := [get x 6, get x 8]) (vs := [.bytes _, .uint _]) ⟨⟨_, is_get hx rfl (by shows)⟩, ⟨_, is_get hx rfl (by shows)⟩, trivial⟩

theorem holds_source (hx : Is ctx red Δ x importTy (importView t.sources u)) (hp : Is ctx red Δ p peerTy pv) (is : P.Is pv)
    (h : Holds ctx red Δ (source x p)) : OfLedger P u := by
  obtain ⟨log, domain⟩ := holds_and2 h
  obtain ⟨l, dm, _⟩ := is
  obtain ⟨_, il, rfl⟩ := is_field (i := 3) hp rfl l
  obtain ⟨_, id, rfl⟩ := is_field (i := 1) hp rfl dm
  exact ⟨holds_eq_bytes (is_get hx rfl (by shows)) il log, holds_eq_bytes (is_get hx rfl (by shows)) id domain⟩

theorem holds_fromState {st : Term} {S : Noted} {sv : Val} {σ : Ty} (hx : Is ctx red Δ x importTy (importView t.sources u))
    (hp : Is ctx red Δ p peerTy pv) (is : P.Is pv) (hs : Is ctx red Δ st σ sv) (isS : S.Is sv) (h : Holds ctx red Δ (fromState x p st)) :
    OfLedger P u ∧ Noted.of u = S := by
  obtain ⟨src, same⟩ := holds_and2 h
  exact ⟨holds_source hx hp is src, (Noted.agrees (holds_eq hs (is_stateOf hx) same) isS (Noted.val_is _)).symm⟩

theorem holds_known (hx : Is ctx red Δ x importTy (importView t.sources u)) (hp : Is ctx red Δ p peerTy pv) (is : P.Is pv)
    (h : Holds ctx red Δ (known x p)) : Believed t.sources P u := by
  obtain ⟨src, h⟩ := holds_and2 h
  refine ⟨holds_source hx hp is src, ?_⟩
  obtain ⟨_, _, tr, _, bs⟩ := is
  obtain ⟨tv, it, tr⟩ := is_field (i := 4) hp rfl tr
  obtain ⟨bv, ib, bs⟩ := is_field (i := 0) hp rfl bs
  rcases holds_or2 h with h | h
  · obtain ⟨z, rfl, e⟩ := holds_is ib (is_stateOf hx) h
    cases hb : P.base with
    | none => rw [hb] at bs; cases bs
    | some b =>
      rw [hb] at bs
      obtain ⟨_, e', bs⟩ := bs
      cases e'
      exact .inl (by rw [Noted.agrees e bs (Noted.val_is _)])
  · obtain ⟨who, after⟩ := holds_and2 h
    refine .inr ⟨fun c hc => ?_, fun hn => ?_, fun b hb => ?_⟩
    · rw [hc] at tr
      obtain ⟨_, rfl, rfl⟩ := tr
      rcases is_matchOpt okNe it who with ⟨e, _⟩ | ⟨_, e, who⟩
      · cases e
      · cases e
        exact holds_eq_bytes (is_get hx.push rfl (by shows)) is_bound who
    · rw [hn] at tr
      cases tr
      rcases is_matchOpt okNe it who with ⟨_, who⟩ | ⟨_, e, _⟩
      · simpa using ((is_get (v := .bool (u.carried.configured t.sources)) (name := "configured") hx rfl (by shows)).gives who).symm
      · cases e
    · rw [hb] at bs
      obtain ⟨_, rfl, bs⟩ := bs
      rcases is_matchOpt okNe ib after with ⟨e, _⟩ | ⟨_, e, after⟩
      · cases e
      · cases e
        obtain ⟨_, i1, rfl⟩ := is_field (i := 1) (is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (stateTy, _))) rfl bs.2
        exact holds_lt i1 (is_get hx.push rfl (by shows)) rfl rfl after
end import_

theorem holds_objectIn {x : Term} {u : ImportUse} {test : Term → Term} (hx : Is ctx red Δ x importTy (importView t.sources u))
    (h : Holds ctx red Δ (objectIn x test)) :
    ∃ o, u.carried.row = .object o ∧ Holds ctx red ((rowObjectTy, rowObject o) :: Δ) (test (bound Δ.length)) := by
  obtain ⟨y, e, h⟩ := holds_only (is_get hx rfl (v := rowView u.carried.row) (by shows)) (k := 1) (name := "Object") rfl h
  cases hr : u.carried.row with
  | object o =>
    rw [hr] at e
    obtain ⟨_, rfl⟩ := variantVal_inj e
    exact ⟨o, rfl, h⟩
  | _ => rw [hr] at e; simp [rowView, variantVal] at e

theorem holds_handedOver (s : Sees t place ref ctx) {x p q : Term} {u : ImportUse} {pv qv : Val} {P Q : Peer} {σ : Ty}
    (hx : Is ctx red Δ x importTy (importView t.sources u)) (hp : Is ctx red Δ p peerTy pv) (is : P.Is pv)
    (hq : Is ctx red Δ q σ qv) (isQ : Q.Is qv) (h : Holds ctx red Δ (handedOver x p q)) : HandedOver t.sources ref P u Q := by
  obtain ⟨believed, signed, h⟩ := holds_all h
  refine ⟨holds_known hx hp is believed, ?_⟩
  obtain ⟨o, row, h⟩ := holds_objectIn hx h
  obtain ⟨guarded, y, dec, ok, under, h⟩ := holds_rowSays s is_bound (k := 2) rfl h
  obtain ⟨m, isM⟩ := Handover.read (d := 30) ok
  obtain ⟨sameEra, from_, h⟩ := holds_all h
  have inM := is_bound (ctx := ctx) (red := red) (Δ := under :: (rowObjectTy, rowObject o) :: Δ) (p := (handoverTy, y))
  obtain ⟨_, ie, me⟩ := is_field (i := 0) inM rfl isM.1
  obtain ⟨_, io, mo⟩ := is_field (i := 1) inM rfl isM.2.1
  obtain ⟨_, inew, mn⟩ := is_field (i := 2) inM rfl isM.2.2
  cases me; cases mo; cases mn
  obtain ⟨log, dom, tr, er, _⟩ := is
  obtain ⟨_, il, l⟩ := is_field (i := 3) hp rfl log
  obtain ⟨_, id, d⟩ := is_field (i := 1) hp rfl dom
  obtain ⟨tv, it, tr⟩ := is_field (i := 4) hp rfl tr
  obtain ⟨_, iera, e⟩ := is_field (i := 2) hp rfl er
  cases l; cases d; cases e
  have committee := is_get (i := 0) (name := "committee") hx rfl (v := .bytes u.carried.attestation.committeeConfigHash) (by shows)
  have old : u.carried.attestation.committeeConfigHash = m.old := (holds_eq_bytes io (committee.inside [_, _, _]) from_).symm
  have era : m.era = P.era := holds_eq_uint ie (iera.inside [_, _, _]) sameEra
  have trusted : P.trust = some m.old := by
    obtain ⟨z, rfl, e⟩ := holds_is it committee signed
    cases ht : P.trust with
    | none => rw [ht] at tr; cases tr
    | some c =>
      rw [ht] at tr
      obtain ⟨_, e', rfl⟩ := tr
      cases e'
      rw [← old, agrees_bytes e rfl rfl]
  refine ⟨o, m, row, ⟨guarded, y, dec, isM⟩, trusted, old, era, ?_⟩
  obtain ⟨n, e, h⟩ := holds_has (is_add (iera.inside [_, _, _]) is_u64) h
  split at e
  · cases e
    have made := is_record (ctx := ctx) (red := red)
      (Δ := (.u64, .uint (P.era + UInt64.toNat 1)) :: (handoverTy, y) :: under :: (rowObjectTy, rowObject o) :: Δ) (fs := [("base", .option stateTy), ("domain", .bytes32), ("era", .u64), ("log", .bytes32), ("trust", .option .bytes32)])
      (ts := [_, _, _, _, _]) (vs := [_, _, _, _, _]) ⟨⟨_, (is_someOf (is_stateOf hx)).inside [_, _, _, _]⟩, ⟨_, id.inside [_, _, _, _]⟩, ⟨_, is_bound⟩, ⟨_, il.inside [_, _, _, _]⟩, ⟨_, is_someOf inew.push⟩, trivial⟩
    have same := holds_eq (hq.inside [_, _, _, _]) made h
    refine Peer.agrees same isQ ⟨⟨_, by simp [fields, CborVal.field?], rfl⟩, ⟨_, by simp [fields, CborVal.field?], rfl⟩, ⟨_, by simp [fields, CborVal.field?], _, rfl, rfl⟩,
      ⟨_, by simp [fields, CborVal.field?], rfl⟩, ⟨_, by simp [fields, CborVal.field?], _, rfl, Noted.val_is _⟩⟩
  · cases e

/-! ## How a vault and a peer change -/

section closing
variable {v c was x w p q d : Term} {vv cv wv : Val} {V : Vault} {C W : Closing} {u : ImportUse} {σ : Ty}

/-- The guard's clock test is exact: a sum too large for a time is later than now. -/
theorem gives_before (s : Sees t place ref ctx) (hv : Is ctx red Δ v vaultTy vv) (isV : V.Is vv) (hc : Is ctx red Δ c closingTy cv) (isC : C.Is cv)
    {b : Bool} (h : Gives ctx red Δ (before v c) (.ok (.bool b))) : b = decide (t.effectiveTimeMs < V.ends C) := by
  obtain ⟨_, i1, rfl⟩ := is_field (i := 0) hc rfl isC.1
  obtain ⟨_, i2, rfl⟩ := is_field (i := 5) hv rfl isV.2.2.2.1
  have small := s.small
  have fits := is_add i1 i2
  split at fits
  · rcases is_matchOpt okNe fits h with ⟨e, _⟩ | ⟨_, e, h⟩
    · cases e
    · cases e
      rw [← s.now]
      exact gives_lt is_now is_bound rfl rfl h
  · rename_i big
    rcases is_matchOpt okNe fits h with ⟨_, h⟩ | ⟨_, e, _⟩
    · have := is_yes.gives h
      simp only [CborVal.bool.injEq] at this
      subst this
      exact (decide_eq_true (show t.effectiveTimeMs < C.sinceMs + V.waitMs by omega)).symm
    · cases e

theorem holds_later (hw : Is ctx red Δ was closingTy cv) (isC : C.Is cv) (hx : Is ctx red Δ x importTy (importView t.sources u))
    (h : Holds ctx red Δ (later was x)) : Later C u := fun S hS => by
  obtain ⟨sv, i1, st⟩ := is_field (i := 1) hw rfl isC.2
  rw [hS] at st
  obtain ⟨_, rfl, st⟩ := st
  rcases is_matchOpt okNe i1 h with ⟨e, _⟩ | ⟨_, e, h⟩
  · cases e
  · cases e
    obtain ⟨_, i2, rfl⟩ := is_field (i := 1) (is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (stateTy, _))) rfl st.2
    exact holds_lt i2 (is_get (i := 8) hx.push rfl (by shows)) rfl rfl h

theorem holds_afterShowing {W : Option Closing} (hc : Is ctx red Δ was closingTy cv) (isC : C.Is cv)
    (hx : Is ctx red Δ x importTy (importView t.sources u)) (hw : Is ctx red Δ w σ wv) (isW : OptIs Closing.Is W wv)
    (h : Holds ctx red Δ (eq w (afterShowing was x))) : AfterShowing C u W := by
  obtain ⟨_, i1, rfl⟩ := is_field (i := 0) hc rfl isC.1
  obtain ⟨y, g, e⟩ := holds_eq_gives hw h
  rcases gives_ite okNe g with ⟨c, g⟩ | ⟨_, g⟩
  · obtain ⟨l, since⟩ := holds_and2 c
    cases is_none.gives g
    exact .inl ⟨agrees_opt Closing.agrees e isW rfl, holds_later hc isC hx l, holds_le i1 (is_get (i := 8) hx rfl (by shows)) rfl rfl since⟩
  · cases (is_someOf (is_record (ctx := ctx) (red := red) (Δ := Δ) (fs := [("sinceMs", .u64), ("state", .option stateTy)]) (ts := [_, _]) (vs := [_, _])
      ⟨⟨_, i1⟩, ⟨_, is_someOf (is_stateOf hx)⟩, trivial⟩)).gives g
    exact .inr (agrees_opt Closing.agrees e isW ⟨_, rfl, ⟨_, by simp [fields, CborVal.field?], rfl⟩, ⟨_, by simp [fields, CborVal.field?], _, rfl, Noted.val_is _⟩⟩)

theorem holds_near (s : Sees t place ref ctx) {a : Term} {n : Nat} (ha : Is ctx red Δ a .u64 (.uint n)) (h : Holds ctx red Δ (near a)) :
    t.effectiveTimeMs ≤ n + 600000 ∧ n ≤ t.effectiveTimeMs + 600000 := by
  obtain ⟨l, r⟩ := holds_and2 h
  obtain ⟨_, e, l⟩ := holds_has (is_add ha is_u64) l
  obtain ⟨_, e', r⟩ := holds_has (is_add is_now is_u64) r
  split at e
  · split at e'
    · cases e; cases e'
      have one := holds_le is_now is_bound rfl rfl l
      have two := holds_le ha.push is_bound rfl rfl r
      rw [s.now] at one two
      exact ⟨one, two⟩
    · cases e'
  · cases e

theorem holds_mayClose (s : Sees t place ref ctx) {vault : Term} {id : Digest32} (hv : Is ctx red Δ v vaultTy vv) (isV : V.Is vv)
    (hi : Is ctx red Δ vault .bytes32 (.bytes id)) (hc : Is ctx red Δ c closingTy cv) (isC : C.Is cv)
    (h : Holds ctx red Δ (mayClose v vault c)) : MayClose t place ref id V C := by
  obtain ⟨_, st, isS⟩ := is_field (i := 1) hc rfl isC.2
  obtain ⟨_, claim, rfl⟩ := is_field (i := 2) hv rfl isV.2.1
  obtain ⟨_, away, isA⟩ := is_field (i := 1) hv rfl isV.2.2.2.2.1
  rcases holds_or2 h with h | h
  · obtain ⟨none, base, h⟩ := holds_all h
    obtain ⟨_, ib, isB⟩ := is_field (i := 0) away rfl isA.2.2.2.2
    refine .inl ⟨?_, agrees_opt Noted.agrees (holds_eq st ib base) isS isB, ?_⟩
    · have this : ctx.imports.length = 0 := holds_len is_imports none
      rw [s.imports, List.length_map] at this
      exact List.eq_nil_of_length_eq_zero this
    · obtain ⟨y, hy, p, h⟩ := holds_any is_refs h
      rw [s.refs] at hy
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hy
      obtain ⟨guarded, y, dec, ok, under, h⟩ := holds_objectSays s is_bound (k := 0) rfl h
      obtain ⟨m, isM⟩ := Deposit.read (d := 30) ok
      have inM := is_bound (ctx := ctx) (red := red) (Δ := under :: (objectTy, objectView o) :: p :: Δ) (p := (depositTy, y))
      obtain ⟨_, i1, e1⟩ := is_field (i := 3) inM rfl isM.2.2.2
      obtain ⟨_, i2, e2⟩ := is_field (i := 1) inM rfl isM.2.1
      cases e1; cases e2
      obtain ⟨here, signs⟩ := holds_and2 h
      exact ⟨o, ho, m, ⟨guarded, y, dec, isM⟩, holds_eq_bytes i1 (hi.inside [_, _, _, _]) here, s.signers ▸ holds_signedBy i2 signs⟩
  · obtain ⟨u, acts, h⟩ := holds_theImport s h
    have hx := is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (importTy, importView t.sources u))
    obtain ⟨k, state, h⟩ := holds_all h
    refine .inr ⟨u, acts, holds_known hx away.push isA k, ?_, ?_⟩
    · obtain ⟨z, rfl, e⟩ := holds_is st.push (is_stateOf hx) state
      cases hs : C.state with
      | none => rw [hs] at isS; cases isS
      | some S =>
        rw [hs] at isS
        obtain ⟨_, e', isS⟩ := isS
        cases e'
        rw [Noted.agrees e isS (Noted.val_is _)]
    · obtain ⟨y, e, h⟩ := holds_only (is_get (i := 3) hx rfl (v := rowView u.carried.row) (by shows)) (k := 0) (name := "Account") rfl h
      cases hr : u.carried.row with
      | account k n =>
        rw [hr] at e
        obtain ⟨_, rfl⟩ := variantVal_inj e
        obtain ⟨res, signs⟩ := holds_and2 h
        have inA := is_bound (ctx := ctx) (red := red) (Δ := (importTy, importView t.sources u) :: Δ)
          (p := (.record [("balance", .u256), ("owner", .bytes32), ("resourceId", .bytes32)],
            fields [("balance", amountBytes n.val), ("owner", .bytes k.1), ("resourceId", .bytes k.2)]))
        exact ⟨k, n, rfl, holds_eq_bytes (is_get (i := 2) inA rfl (by simp [fields, CborVal.field?] <;> rfl)) claim.push2 res,
          s.signers ▸ holds_signedBy (is_get (i := 1) inA rfl (by simp [fields, CborVal.field?] <;> rfl)) signs⟩
      | _ => rw [hr] at e; simp [rowView, variantVal] at e

end closing

theorem ownership_same {d : Nat} {g : OwnershipGuard} {r k : Digest32} {b : Bool}
    (h : valEq (d+3) (ownershipView g) (ownershipView (.ownedByPredicate r k b)) = true) : g = .ownedByPredicate r k b := by
  cases g <;> simp [ownershipView, variantVal, fields, valEq, CborVal.field?] at h ⊢
  simp [h]

/-- The object at input `i` lives on: one output is its next version, under the same guard, and its datum
    is `P`. -/
def Becomes (t : CheckedTx) (i : Nat) (P : VersionedObject → Val → Prop) : Prop :=
  ∃ own o q, t.loaded.inputs[i]? = some own ∧ (o, q) ∈ t.loaded.outputs.zip t.body.proposedOutputs ∧ q.identity = .successor i ∧
    (∀ r k b, own.ownership = .ownedByPredicate r k b → o.ownership = .ownedByPredicate r k b) ∧
    ∃ y, decodeLedgerCbor o.datum = .ok y ∧ P own y

theorem accepts_becomes (s : Sees t place ref ctx) {i : Term} {n : Nat} {test : Term → Term → Term} (hi : Is ctx red Δ i .u64 (.uint n))
    (h : CRL.Accepts ctx red Δ (becomes i test)) : Becomes t n fun own y => conforms bridgeDatumTy y = true ∧
      ∃ Δ' a d, Is ctx red (Δ' ++ Δ) a objectTy (objectView own) ∧ Is ctx red (Δ' ++ Δ) d bridgeDatumTy y ∧ Holds ctx red (Δ' ++ Δ) (test a d) := by
  have h : Holds ctx red Δ (has (at_ inputs i) fun own => any outputs fun o =>
      all [cases (get o 4) (only 2 1 fun j => eq j i), eq (get o 6) (get own 4), has (decode bridgeDatumTy (get o 1)) fun d => test own d]) :=
    accepts_rules h
  obtain ⟨x, e, h⟩ := holds_has (is_at is_inputs hi) h
  rw [s.inputs, List.getElem?_map] at e
  cases hown : t.loaded.inputs[n]? with
  | none => rw [hown] at e; cases e
  | some own =>
    rw [hown] at e
    cases e
    obtain ⟨y, hy, p, h⟩ := holds_any is_outputs h
    rw [s.outputs] at hy
    obtain ⟨⟨o, q⟩, mem, rfl⟩ := List.mem_map.mp hy
    have inO := is_bound (ctx := ctx) (red := red) (Δ := p :: (objectTy, objectView own) :: Δ) (p := (outputTy, outputView o q))
    have inOwn := (is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (objectTy, objectView own))).inside [(outputTy, outputView o q), p]
    obtain ⟨next, same, h⟩ := holds_all h
    refine ⟨own, o, q, hown, mem, ?_, fun r k b g => ?_, ?_⟩
    · obtain ⟨z, e, next⟩ := holds_only (is_get (i := 4) inO rfl (v := identityView q.identity) (by shows)) (k := 1) (name := "Successor") rfl next
      cases hq : q.identity with
      | successor j =>
        rw [hq] at e
        obtain ⟨_, rfl⟩ := variantVal_inj e
        rw [holds_eq_uint is_bound (hi.inside [_, _, _, _]) next]
      | _ => rw [hq] at e; simp [identityView, variantVal] at e
    · have := holds_eq (is_get (i := 6) inO rfl (v := ownershipView o.ownership) (by shows))
        (is_get (i := 4) inOwn rfl (v := ownershipView own.ownership) (by shows)) same
      rw [g] at this
      exact ownership_same (d := 30) this
    · obtain ⟨y, dec, ok, h⟩ := holds_decode (is_get (i := 1) inO rfl (v := .bytes o.datum) (by shows)) h
      exact ⟨y, dec, ok, [_, _, _, _], _, _, inOwn.push, is_bound, h⟩

theorem holds_vaultStep (s : Sees t place ref ctx) {own v w : Term} {O : VersionedObject} {vv wv : Val} {V W : Vault}
    (ho : Is ctx red Δ own objectTy (objectView O)) (hv : Is ctx red Δ v vaultTy vv) (isV : V.Is vv) (hw : Is ctx red Δ w vaultTy wv) (isW : W.Is wv)
    (h : Holds ctx red Δ (vaultStep own v w)) : VaultMoves t place ref O.ref.objectId V W := by
  obtain ⟨e0, e2, e4, e5, h⟩ := holds_all h
  have keep : ∀ {α : Type} {P : α → Val → Prop} {i : Nat} {name : String} {τ : Ty} {a b : α}, Agrees P →
      [("asset", Ty.bytes32), ("away", peerTy), ("claim", .bytes32), ("closing", .option closingTy), ("limit", .u256), ("waitMs", .u64)][i]? = some (name, τ) →
      FieldIs wv name (P a) → FieldIs vv name (P b) → Holds ctx red Δ (eq (get w i) (get v i)) → a = b := by
    intro α P i name τ a b agrees field fa fb e
    obtain ⟨_, ia, pa⟩ := is_field hw field fa
    obtain ⟨_, ib, pb⟩ := is_field hv field fb
    exact agrees (holds_eq ia ib e) pa pb
  have asset := keep agrees_bytes rfl isW.1 isV.1 e0
  have claim := keep agrees_bytes rfl isW.2.1 isV.2.1 e2
  have limit := keep agrees_amount rfl isW.2.2.1 isV.2.2.1 e4
  have wait := keep agrees_nat rfl isW.2.2.2.1 isV.2.2.2.1 e5
  obtain ⟨_, vc, isVc⟩ := is_field (i := 3) hv rfl isV.2.2.2.2.2
  obtain ⟨_, wc, isWc⟩ := is_field (i := 3) hw rfl isW.2.2.2.2.2
  obtain ⟨_, va, isVa⟩ := is_field (i := 1) hv rfl isV.2.2.2.2.1
  obtain ⟨_, wa, isWa⟩ := is_field (i := 1) hw rfl isW.2.2.2.2.1
  rcases gives_ite okNe h with ⟨away, h⟩ | ⟨_, h⟩
  · have away := keep Peer.agrees rfl isW.2.2.2.2.1 isV.2.2.2.2.1 away
    have to : W = { V with closing := W.closing } := Vault.ext asset claim limit wait away rfl
    rcases is_matchOpt okNe vc h with ⟨rfl, h⟩ | ⟨cv, rfl, h⟩
    · have isOpen : V.closing = none := by
        cases hc : V.closing with
        | none => rfl
        | some c => rw [hc] at isVc; obtain ⟨_, e, _⟩ := isVc; cases e
      obtain ⟨cv, rfl, h⟩ := holds_has wc h
      cases hc : W.closing with
      | none => rw [hc] at isWc; cases isWc
      | some c =>
        rw [hc] at isWc to
        obtain ⟨_, e, isC⟩ := isWc
        cases e
        have inC := is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (closingTy, cv))
        obtain ⟨about, may⟩ := holds_and2 h
        obtain ⟨_, i1, e1⟩ := is_field (i := 0) inC rfl isC.1
        cases e1
        rw [to]
        exact .close c isOpen (holds_near s i1 about) (holds_mayClose s hv.push isV (is_get (i := 3) ho.push rfl (by shows)) inC isC may)
    · cases hc : V.closing with
      | none => rw [hc] at isVc; cases isVc
      | some was =>
        rw [hc] at isVc
        obtain ⟨_, e, isC⟩ := isVc
        cases e
        have inC := is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (closingTy, cv))
        obtain ⟨early, h⟩ := holds_and2 h
        obtain ⟨u, acts, h⟩ := holds_theImport s h
        obtain ⟨k, l, after⟩ := holds_all h
        have hx := is_bound (ctx := ctx) (red := red) (Δ := (closingTy, cv) :: Δ) (p := (importTy, importView t.sources u))
        rw [to]
        exact .shown was u W.closing hc (by simpa using gives_before s hv.push isV inC isC early) acts (holds_known hx va.push2 isVa k)
          (holds_later inC.push isC hx l) (holds_afterShowing inC.push isC hx wc.push2 isWc after)
  · obtain ⟨u, acts, h⟩ := holds_theImport s h
    obtain ⟨handed, h⟩ := holds_and2 h
    have hx := is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (importTy, importView t.sources u))
    have to : W = { V with away := W.away, closing := W.closing } := Vault.ext asset claim limit wait rfl rfl
    rw [to]
    refine .handover u W.away W.closing acts (holds_handedOver s hx va.push isVa wa.push isWa handed) ?_
    rcases is_matchOpt okNe vc.push h with ⟨rfl, h⟩ | ⟨cv, rfl, h⟩
    · refine .inl ⟨?_, ?_⟩
      · cases hc : V.closing with
        | none => rfl
        | some c => rw [hc] at isVc; obtain ⟨_, e, _⟩ := isVc; cases e
      · have := holds_isNone wc.push h
        subst this
        cases hc : W.closing with
        | none => rfl
        | some c => rw [hc] at isWc; obtain ⟨_, e, _⟩ := isWc; cases e
    · cases hc : V.closing with
      | none => rw [hc] at isVc; cases isVc
      | some was =>
        rw [hc] at isVc
        obtain ⟨_, e, isC⟩ := isVc
        cases e
        have inC := is_bound (ctx := ctx) (red := red) (Δ := (importTy, importView t.sources u) :: Δ) (p := (closingTy, cv))
        obtain ⟨early, l, after⟩ := holds_all h
        refine .inr ⟨was, rfl, by simpa using gives_before s hv.push2 isV inC isC early, ?_, holds_afterShowing inC isC hx.push wc.push2 isWc after⟩
        rcases holds_or2 l with l | l
        · obtain ⟨_, st, isS⟩ := is_field (i := 1) inC rfl isC.2
          obtain ⟨z, rfl, e⟩ := holds_is st (is_stateOf hx.push) l
          cases hs : was.state with
          | none => rw [hs] at isS; cases isS
          | some S =>
            rw [hs] at isS
            obtain ⟨_, e', isS⟩ := isS
            cases e'
            exact .inl (by rw [Noted.agrees e isS (Noted.val_is _)])
        · exact .inr (holds_later inC isC hx.push l)

theorem conforms_vault {x y : Val} (ok : conforms bridgeDatumTy x = true) (e : x = variantVal "Vault" y) : ∃ v : Vault, v.Is y := by
  subst e
  exact Vault.read (d := 26) (conforms_case (d := 32) ok rfl)
theorem conforms_peer {x y : Val} (ok : conforms bridgeDatumTy x = true) (e : x = variantVal "Peer" y) : ∃ p : Peer, p.Is y := by
  subst e
  exact Peer.read (d := 28) (conforms_case (d := 32) ok rfl)

/-- **What a vault becomes** when the guard accepts consuming it. -/
theorem accepts_moves (s : Sees t place ref ctx) {i v : Term} {n : Nat} {vv : Val} {V : Vault} (hi : Is ctx red Δ i .u64 (.uint n))
    (hv : Is ctx red Δ v vaultTy vv) (isV : V.Is vv) (h : CRL.Accepts ctx red Δ (moves i v)) :
    Becomes t n fun own x => ∃ y W, x = variantVal "Vault" y ∧ Vault.Is W y ∧ VaultMoves t place ref own.ref.objectId V W := by
  obtain ⟨own, o, q, hown, mem, next, same, x, dec, ok, Δ', a, d, ha, hd, h⟩ := accepts_becomes s hi h
  refine ⟨own, o, q, hown, mem, next, same, x, dec, ?_⟩
  obtain ⟨y, e, h⟩ := holds_only hd (k := 4) (name := "Vault") rfl h
  obtain ⟨W, isW⟩ := conforms_vault ok e
  exact ⟨y, W, e, isW, holds_vaultStep s ha.push (hv.inside Δ').push isV is_bound isW h⟩

/-- **What a peer becomes** when the guard accepts consuming it: only what a handover makes of it. -/
theorem accepts_peerMoves (s : Sees t place ref ctx) {i p : Term} {n : Nat} {pv : Val} {P : Peer} (hi : Is ctx red Δ i .u64 (.uint n))
    (hp : Is ctx red Δ p peerTy pv) (isP : P.Is pv) (h : CRL.Accepts ctx red Δ (peerMoves i p)) :
    Becomes t n fun _ x => ∃ y Q u, x = variantVal "Peer" y ∧ Peer.Is Q y ∧ ActsOn t place u ∧ HandedOver t.sources ref P u Q := by
  obtain ⟨own, o, q, hown, mem, next, same, x, dec, ok, Δ', a, d, ha, hd, h⟩ := accepts_becomes s hi h
  refine ⟨own, o, q, hown, mem, next, same, x, dec, ?_⟩
  obtain ⟨y, e, h⟩ := holds_only hd (k := 3) (name := "Peer") rfl h
  obtain ⟨Q, isQ⟩ := conforms_peer ok e
  obtain ⟨u, acts, h⟩ := holds_theImport s h
  exact ⟨y, Q, u, e, isQ, acts, holds_handedOver s is_bound (hp.inside Δ').push2 isP is_bound.push isQ h⟩

end rules

end ChronologLedger.Bridge
