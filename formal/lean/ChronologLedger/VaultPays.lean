import ChronologLedger.VaultRules

/-!
# The vault's guard, on payouts and on messages

The rest of `VaultRules.lean`: what the guard asks of a withdrawal from a vault, of a new message,
vault or peer, and what acceptance says at each place it judges (`accepts_input`, `accepts_output`,
`accepts_withdrawal`). Any other place it refuses (`refuses_grant`, `refuses_revocation`).
-/

namespace ChronologLedger.Bridge

open CRL Build VaultProgram

/-- What the outputs pay `to` of a resource, to `to` alone and with no capability attached. -/
def paidOut (outputs : List VersionedObject) (to : PrincipalId) (r : ResourceId) : Nat :=
  (outputs.map fun o => if o.ownership = .ownedByPrincipal to ∧ o.capability = none then quantityOf r o.resources else 0).sum

/-- `u` shows an exit from `vault` of exactly `amount`, and the outputs pay it to whom the exit names. -/
def PaysExit (t : CheckedTx) (ref vault : Digest32) (v : Vault) (amount : Nat) (u : ImportUse) : Prop :=
  ∃ o m, u.carried.row = .object o ∧ IsExit ref o m ∧ m.vault = vault ∧ m.claim = v.claim ∧ m.amount = amount ∧
    amount ≤ paidOut t.loaded.outputs m.to v.asset

/-- `u` shows that someone who signed this transition holds `amount` of `claim` there: exactly, in an
    account, or in an object of their own. -/
def Claimed (t : CheckedTx) (claim : ResourceId) (amount : Nat) (u : ImportUse) : Prop :=
  (∃ k n, u.carried.row = .account k n ∧ k.2 = claim ∧ n.val = amount ∧ k.1 ∈ t.body.requiredSigners) ∨
  ∃ o who, u.carried.row = .object o ∧ o.ownership = .ownedByPrincipal who ∧ who ∈ t.body.requiredSigners ∧
    amount ≤ quantityOf claim o.resources
abbrev PaysClaim (t : CheckedTx) (v : Vault) (amount : Nat) (u : ImportUse) : Prop := Claimed t v.claim amount u

/-- A deposit into `vault` of exactly `amount` is consumed and paid back to whoever paid it in; if the
    vault noted a final state, that state shows that the deposit was never taken up there. -/
def Returns (t : CheckedTx) (place : PredicateTarget) (ref vault : Digest32) (v : Vault) (amount : Nat) (final : Option Noted) : Prop :=
  ∃ o m, t.loaded.inputs = [o] ∧ IsDeposit ref o m ∧ m.vault = vault ∧ m.amount = amount ∧ amount ≤ paidOut t.loaded.outputs m.payer v.asset ∧
    match final with
    | none => t.imports = []
    | some s => ∃ u id, ActsOn t place u ∧ OfLedger v.away u ∧ Noted.of u = s ∧ u.carried.row = .unused v.claim id ∧
      importId t.body.logId t.body.domainId (.object ⟨o.ref.objectId, 0⟩) = .ok id

/-- What stands behind a payout of `amount` from `vault`. An open vault pays an exit it believes. One that
    is closing pays nothing until closing has run out; then it pays by the final state alone: an exit or
    a claim in that state, or a deposit that state had not taken up. -/
def Backed (t : CheckedTx) (place : PredicateTarget) (ref vault : Digest32) (v : Vault) (amount : Nat) : Prop :=
  match v.closing with
  | none => t.loaded.inputs = [] ∧ ∃ u, ActsOn t place u ∧ Believed t.sources v.away u ∧ PaysExit t ref vault v amount u
  | some c => v.ends c ≤ t.effectiveTimeMs ∧
    ((t.loaded.inputs = [] ∧ ∃ u, c.state = some (Noted.of u) ∧ ActsOn t place u ∧ OfLedger v.away u ∧
        (PaysExit t ref vault v amount u ∨ PaysClaim t v amount u)) ∨
      Returns t place ref vault v amount c.state)

/-- Nothing else moves in a payout: no other account is drawn on, and nothing is minted or burned. -/
def Alone (t : CheckedTx) (k : AccountKey) (asset : ResourceId) : Prop := k.2 = asset ∧ t.body.resourceDeltas = [] ∧
  ∀ j ∈ touchedAccounts t.body, withdrawnFrom t.body.withdrawals j % 2 ^ 256 = 0 ∨ j = k

/-- An account the transition touches is that of the vault `vault`, and holds `asset`. -/
def VaultAccount (t : CheckedTx) (vault : Digest32) (asset : ResourceId) (k : AccountKey) : Prop :=
  k ∈ touchedAccounts t.body ∧ k.1 = objectPrincipal vault ∧ k.2 = asset

/-- What the deposit message `m` announces was paid into an open vault, which gave nothing out, and stays
    within its limit. No payment here settles what a guarded object owes. -/
def TakenIn (t : CheckedTx) (ref : Digest32) (m : Deposit) : Prop :=
  (∀ x ∈ t.loaded.outputs.zip t.body.proposedOutputs, x.2.allocatedTo = none) ∧
  (∃ o ∈ t.loaded.refs, ∃ v, IsVault ref o v ∧ o.ref.objectId = m.vault ∧ v.closing = none) ∧
  ∃ o ∈ t.loaded.refs, ∃ v k, IsVault ref o v ∧ o.ref.objectId = m.vault ∧ VaultAccount t m.vault v.asset k ∧
    withdrawnFrom t.body.withdrawals k % 2 ^ 256 = 0 ∧ paidInto (t.body.proposedOutputs.flatMap (·.credits)) k % 2 ^ 256 = m.amount ∧
    balanceOf t.accounts k % 2 ^ 256 + m.amount ≤ v.limit

def guardedB (ref : Digest32) : OwnershipGuard → Bool
  | .ownedByPredicate r _ true => r = ref
  | _ => false
theorem guardedB_of {ref : Digest32} {g : OwnershipGuard} (h : guardedB ref g = true) : GuardedBy ref g := by
  unfold guardedB at h
  split at h
  · exact ⟨_, by simp only [decide_eq_true_eq] at h; rw [h]⟩
  · cases h

/-- A new object that holds nothing and carries no capability, the only thing the guard gets in this
    transition: so nothing is announced twice. -/
def Alone.Message (t : CheckedTx) (ref : Digest32) (o : VersionedObject) (q : ProposedObject) : Prop :=
  o.resources = [] ∧ o.capability = none ∧ (∀ j, q.identity ≠ .successor j) ∧
    (t.loaded.outputs.zip t.body.proposedOutputs).countP (fun p => guardedB ref p.1.ownership) ≤ 1

/-- The output is the next version of a consumed object of the same kind. -/
def Continues (t : CheckedTx) (ref : Digest32) (q : ProposedObject) (tag : String) : Prop :=
  ∃ j own, q.identity = .successor j ∧ t.loaded.inputs[j]? = some own ∧ Says ref own.ownership own.datum tag fun _ => True

/-- Everything the guard lets be made, by its datum. -/
inductive Created (t : CheckedTx) (ref : Digest32) (o : VersionedObject) (q : ProposedObject) : Val → Prop
  | deposit {y : Val} (m : Deposit) (is : m.Is y) (alone : Alone.Message t ref o q) (some_ : 0 < m.amount) (takenIn : TakenIn t ref m) :
      Created t ref o q (variantVal "Deposit" y)
  /-- An exit says no more than what the transition burned of the claim. -/
  | exit {y : Val} (m : Exit) (is : m.Is y) (alone : Alone.Message t ref o q) (some_ : 0 < m.amount)
      (burned : m.amount ≤ quantityOf m.claim (burnsOf t.body.resourceDeltas)) : Created t ref o q (variantVal "Exit" y)
  /-- Someone to whom the log's authority gives the role announces a handover. -/
  | handover {y : Val} (m : Handover) (is : m.Is y) (alone : Alone.Message t ref o q) (changes : m.old ≠ m.new)
      (by_ : ∃ who ∈ t.body.requiredSigners, (who, handoverRole.toUTF8) ∈ t.caps) : Created t ref o q (variantVal "Handover" y)
  /-- A peer comes only from a peer. -/
  | peer {y : Val} (from_ : Continues t ref q "Peer") : Created t ref o q (variantVal "Peer" y)
  /-- A vault comes from a vault, or is opened: new, not closing, and with no state noted. -/
  | vault {y : Val} (v : Vault) (is : v.Is y) (holds : 0 < v.limit)
      (from_ : ((∀ j, q.identity ≠ .successor j) ∧ v.closing = none ∧ v.away.base = none) ∨ Continues t ref q "Vault") :
      Created t ref o q (variantVal "Vault" y)

/-- Everything the guard lets be consumed, by its datum. Exits and handovers stay. -/
inductive Consumed (t : CheckedTx) (i : Nat) (ref : Digest32) : Val → Prop
  /-- A deposit message goes only when its vault pays out. -/
  | deposit {y : Val} (m : Deposit) (is : m.Is y) (paid : ∃ k ∈ touchedAccounts t.body, k.1 = objectPrincipal m.vault ∧
      withdrawnFrom t.body.withdrawals k % 2 ^ 256 ≠ 0) : Consumed t i ref (variantVal "Deposit" y)
  | peer {y : Val} (p : Peer) (is : p.Is y) (becomes : Becomes t i fun _ x => ∃ z q u, x = variantVal "Peer" z ∧ Peer.Is q z ∧
      ActsOn t (.input i) u ∧ HandedOver t.sources ref p u q) : Consumed t i ref (variantVal "Peer" y)
  | vault {y : Val} (v : Vault) (is : v.Is y) (becomes : Becomes t i fun own x => ∃ z w, x = variantVal "Vault" z ∧ Vault.Is w z ∧
      VaultMoves t (.input i) ref own.ref.objectId v w) : Consumed t i ref (variantVal "Vault" y)

section rules
variable {t : CheckedTx} {place : PredicateTarget} {ref : Digest32} {ctx : TransitionContext} {red : Ty} {Δ : Scope}

/-! ## Amounts -/

theorem holds_paysTo {a b : Term} {o : VersionedObject} {q : ProposedObject} {to : ByteArray} (ho : Is ctx red Δ a outputTy (outputView o q))
    (hb : Is ctx red Δ b .bytes32 (.bytes to)) (h : Holds ctx red Δ (paysTo a b)) : o.ownership = .ownedByPrincipal to ∧ o.capability = none := by
  obtain ⟨cap, own⟩ := holds_and2 h
  constructor
  · obtain ⟨k, name, σ, x, arm, e, hk, harm, run⟩ := gives_cases okNe (is_get (i := 6) ho rfl (v := ownershipView o.ownership) (by shows)) own
    match k, hk, harm with
    | 0, _, harm | 1, _, harm | 3, _, harm => cases harm; exact (no_holds run).elim
    | k+4, hk, _ => simp at hk
    | 2, hk, harm =>
      cases hk
      cases harm
      cases hg : o.ownership with
      | ownedByPrincipal p =>
        rw [hg] at e
        obtain ⟨_, rfl⟩ := variantVal_inj e
        rw [holds_eq_bytes is_bound hb.push run]
      | _ => rw [hg] at e; simp [ownershipView, variantVal] at e
  · have := (is_get (i := 3) (v := .bool o.capability.isSome) ho rfl (by shows)).gives (holds_not cap)
    simpa using this.symm

/-- What a program finds in a list of entries is there: no more than they hold. -/
theorem heldOf_le {a b : Term} {n : Nat} {es : List ResourceEntry} {r : ResourceId} {w : Val} (ha : Is ctx red Δ a (.vec resourceTy n) (.array (es.map entryView)))
    (hb : Is ctx red Δ b .bytes32 (.bytes r)) (h : Gives ctx red Δ (heldOf a b) (.ok w)) : ∃ m, asNat w = some m ∧ m ≤ quantityOf r es := by
  obtain ⟨σ, acc, hi, folds⟩ := gives_fold ha h
  have start := (is_u256 [] _ _ hi).2
  have grows : ∀ m, asNat acc = some m → ∃ m', asNat w = some m' ∧ m' ≤ m + quantityOf r es := by
    clear ha hi start h
    generalize hxs : es.map entryView = xs at folds
    induction folds generalizing es with
    | nil acc => intro m hm; exact ⟨m, hm, by omega⟩
    | @cons x xs acc next out step _ ih =>
      intro m hm
      cases es with
      | nil => simp at hxs
      | cons e es =>
        simp only [List.map_cons, List.cons.injEq] at hxs
        obtain ⟨rfl, rfl⟩ := hxs
        have inE := is_bound (ctx := ctx) (red := red) (Δ := (σ, acc) :: Δ) (p := (resourceTy, entryView e))
        have sum : quantityOf r (e :: es) = (if e.resourceId = r then e.quantity else 0) + quantityOf r es := by
          simp [quantityOf]
        rcases gives_ite okNe step with ⟨same, g⟩ | ⟨_, g⟩
        · have is := holds_eq_bytes (is_get (i := 1) inE rfl (by shows)) hb.push2 same
          have v := (is_get (i := 0) inE rfl (v := amountBytes e.quantity) (by shows)).gives g
          obtain ⟨m', hm', le⟩ := ih rfl (e.quantity % 2 ^ 256) (by rw [v]; exact asNat_u256 _)
          have := Nat.mod_le e.quantity (2 ^ 256)
          exact ⟨m', hm', by rw [sum, ite_eq_left is]; omega⟩
        · have v := is_bound'.gives g
          subst v
          obtain ⟨m', hm', le⟩ := ih rfl m hm
          exact ⟨m', hm', by omega⟩
  obtain ⟨m, hm, le⟩ := grows 0 (by rw [start, asNat_u256])
  exact ⟨m, hm, by omega⟩

theorem paidTo_le (s : Sees t place ref ctx) (pairs : t.loaded.outputs.length = t.body.proposedOutputs.length) {a b : Term} {to r : ByteArray} {w : Val}
    (ha : Is ctx red Δ a .bytes32 (.bytes to)) (hb : Is ctx red Δ b .bytes32 (.bytes r)) (h : Gives ctx red Δ (paidTo a b) (.ok w)) :
    ∃ m, asNat w = some m ∧ m ≤ paidOut t.loaded.outputs to r := by
  have is := is_outputs (ctx := ctx) (red := red) (Δ := Δ)
  rw [s.outputs] at is
  obtain ⟨b', rfl, le⟩ := total_le (fun p : VersionedObject × ProposedObject => if p.1.ownership = .ownedByPrincipal to ∧ p.1.capability = none then quantityOf r p.1.resources else 0) is
    (fun ⟨o, q⟩ _ p y g => by
      have inO := is_bound (ctx := ctx) (red := red) (Δ := p :: Δ) (p := (outputTy, outputView o q))
      rcases gives_ite okNe g with ⟨pays, g⟩ | ⟨_, g⟩
      · rw [ite_eq_left (holds_paysTo inO ha.push2 pays)]
        exact heldOf_le (is_get (i := 7) inO rfl (by shows)) hb.push2 g
      · cases is_u256.gives g
        exact ⟨_, asNat_u256 _, by simp⟩) h
  refine ⟨_, rfl, Nat.le_trans le (Nat.le_of_eq ?_)⟩
  have fst : (t.loaded.outputs.zip t.body.proposedOutputs).map Prod.fst = t.loaded.outputs := List.map_fst_zip (by omega)
  simp only [paidOut]
  rw (occs := .pos [2]) [← fst]
  rw [List.map_map]
  rfl

theorem holds_exact (s : Sees t place ref ctx) (pairs : t.loaded.outputs.length = t.body.proposedOutputs.length) {v a m to : Term}
    {asset who : ByteArray} {amount n : Nat} {x : Val} {σ τ : Ty} (hv : Is ctx red Δ (get v 0) .bytes32 (.bytes asset))
    (ha : Is ctx red Δ (get a 5) σ (amountBytes amount)) (small : amount < 2 ^ 256) (hm : Is ctx red Δ (get m 0) τ x) (isN : AmountIs n x)
    (ht : Is ctx red Δ to .bytes32 (.bytes who)) (same : Holds ctx red Δ (eq (get m 0) (get a 5)))
    (enough : Holds ctx red Δ (le (get a 5) (paidTo to (get v 0)))) : n = amount ∧ amount ≤ paidOut t.loaded.outputs who asset := by
  have nat : asNat (amountBytes amount) = some amount := by rw [amountBytes, asNat_u256, Nat.mod_eq_of_lt small]
  constructor
  · refine agrees_amount (holds_eq hm ha same) isN ⟨_, rfl, ?_⟩
    simpa [amountBytes, asNat] using nat
  · obtain ⟨_, _, p, q, gx, gy, ex, ey, le⟩ := holds_le_of enough
    cases ha.gives gx
    rw [nat] at ex
    cases ex
    obtain ⟨m, hm, le'⟩ := paidTo_le s pairs ht hv gy
    rw [hm] at ey
    cases ey
    omega

/-! ## Payouts -/

section payout
variable {v a vault x : Term} {vv : Val} {V : Vault} {id : Digest32} {k : AccountKey} {u : ImportUse}

theorem holds_isExit (s : Sees t place ref ctx) (pairs : t.loaded.outputs.length = t.body.proposedOutputs.length)
    (small : withdrawnFrom t.body.withdrawals k < 2 ^ 256) (hv : Is ctx red Δ v vaultTy vv) (isV : V.Is vv) (hi : Is ctx red Δ vault .bytes32 (.bytes id))
    (ha : Is ctx red Δ a accountTy (accountView t k)) (hx : Is ctx red Δ x importTy (importView t.sources u))
    (h : Holds ctx red Δ (isExit v vault a x)) : PaysExit t ref id V (withdrawnFrom t.body.withdrawals k) u := by
  obtain ⟨o, row, h⟩ := holds_objectIn hx h
  obtain ⟨guarded, y, dec, ok, under, h⟩ := holds_rowSays s is_bound (k := 1) rfl h
  obtain ⟨m, isM⟩ := Exit.read (d := 30) ok
  have inM := is_bound (ctx := ctx) (red := red) (Δ := under :: (rowObjectTy, rowObject o) :: Δ) (p := (exitTy, y))
  obtain ⟨e3, e1, same, enough⟩ := holds_all h
  obtain ⟨_, i0, n0⟩ := is_field (i := 0) inM rfl isM.1
  obtain ⟨_, i1, n1⟩ := is_field (i := 1) inM rfl isM.2.1
  obtain ⟨_, i2, n2⟩ := is_field (i := 2) inM rfl isM.2.2.1
  obtain ⟨_, i3, n3⟩ := is_field (i := 3) inM rfl isM.2.2.2
  cases n1; cases n2; cases n3
  obtain ⟨_, claim, rfl⟩ := is_field (i := 2) hv rfl isV.2.1
  obtain ⟨_, asset, rfl⟩ := is_field (i := 0) hv rfl isV.1
  obtain ⟨n, enough⟩ := holds_exact s pairs (asset.inside [_, _, _])
    ((is_get (i := 5) ha rfl (v := amountBytes (withdrawnFrom t.body.withdrawals k)) (by shows)).inside [_, _, _]) small i0 n0 i2 same enough
  exact ⟨o, m, row, ⟨guarded, y, dec, isM⟩, holds_eq_bytes i3 (hi.inside [_, _, _]) e3, holds_eq_bytes i1 (claim.inside [_, _, _]) e1, n, enough⟩

/-- `c` is the claim: where a vault says it does not matter. -/
theorem holds_claimed (s : Sees t place ref ctx) (small : withdrawnFrom t.body.withdrawals k < 2 ^ 256) {c : Term} {r : ResourceId}
    (claim : Is ctx red Δ c .bytes32 (.bytes r)) (ha : Is ctx red Δ a accountTy (accountView t k)) (hx : Is ctx red Δ x importTy (importView t.sources u))
    (h : Holds ctx red Δ (cases (get x 3) [fun w => all [eq (get w 2) c, eq (get w 0) (get a 5), signedBy (get w 1)],
      fun o => cases (get o 4) (only 4 2 fun who => and2 (signedBy who) (eq (heldOf (get o 5) c) (get a 5))), fun _ => no])) :
    Claimed t r (withdrawnFrom t.body.withdrawals k) u := by
  have taken := is_get (i := 5) ha rfl (v := amountBytes (withdrawnFrom t.body.withdrawals k)) (by shows)
  have nat : asNat (amountBytes (withdrawnFrom t.body.withdrawals k)) = some (withdrawnFrom t.body.withdrawals k) := by
    rw [amountBytes, asNat_u256, Nat.mod_eq_of_lt small]
  obtain ⟨j, name, σ, y, arm, e, hj, harm, run⟩ := gives_cases okNe (is_get (i := 3) hx rfl (v := rowView u.carried.row) (by shows)) h
  match j, hj, harm with
  | 0, hj, harm =>
    cases hj
    cases harm
    cases hr : u.carried.row with
    | account j n =>
      rw [hr] at e
      obtain ⟨_, rfl⟩ := variantVal_inj e
      have inA := is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (.record [("balance", .u256), ("owner", .bytes32), ("resourceId", .bytes32)],
        fields [("balance", amountBytes n.val), ("owner", .bytes j.1), ("resourceId", .bytes j.2)]))
      obtain ⟨res, same, signs⟩ := holds_all run
      have eq_ := holds_eq_bytes (is_get (i := 0) (v := amountBytes n.val) inA rfl (by simp [fields, CborVal.field?] <;> rfl)) taken.push same
      have eq_ : asNat (amountBytes n.val) = asNat (amountBytes (withdrawnFrom t.body.withdrawals k)) := by simp only [amountBytes, eq_]
      rw [nat, amountBytes, asNat_u256, Nat.mod_eq_of_lt n.isLt] at eq_
      exact .inl ⟨j, n, hr, holds_eq_bytes (is_get (i := 2) inA rfl (by simp [fields, CborVal.field?] <;> rfl)) claim.push res, Option.some.inj eq_,
        s.signers ▸ holds_signedBy (is_get (i := 1) inA rfl (by simp [fields, CborVal.field?] <;> rfl)) signs⟩
    | _ => rw [hr] at e; simp [rowView, variantVal] at e
  | 1, hj, harm =>
    cases hj
    cases harm
    cases hr : u.carried.row with
    | object o =>
      rw [hr] at e
      obtain ⟨_, rfl⟩ := variantVal_inj e
      have inO := is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (rowObjectTy, rowObject o))
      obtain ⟨who, e, run⟩ := holds_only (is_get (i := 4) inO rfl (v := ownershipView o.ownership) (by simp [rowObject, fields, CborVal.field?])) (k := 2)
        (name := "OwnedByPrincipal") rfl run
      cases hg : o.ownership with
      | ownedByPrincipal p =>
        rw [hg] at e
        obtain ⟨_, rfl⟩ := variantVal_inj e
        obtain ⟨signs, held⟩ := holds_and2 run
        refine .inr ⟨o, p, hr, hg, s.signers ▸ holds_signedBy is_bound signs, ?_⟩
        obtain ⟨_, held⟩ := held
        obtain ⟨_, _, y, z, gy, gz, e⟩ := inv_eq held
        cases (taken.push2 [] _ _ gz).2
        obtain ⟨m, hm, le⟩ := heldOf_le ((is_get (i := 5) inO rfl (v := .array (o.resources.map entryView)) (by simp [rowObject, fields, CborVal.field?])).push)
          claim.push2 ⟨_, gy⟩
        have same : valEq 33 y (amountBytes (withdrawnFrom t.body.withdrawals k)) = true := by simpa using e.symm
        cases y with
        | bytes b =>
          have := valEq_bytes (d := 32) same
          rw [← this, nat] at hm
          cases hm
          exact le
        | _ => simp [amountBytes, valEq] at same
      | _ => rw [hg] at e; simp [ownershipView, variantVal] at e
    | _ => rw [hr] at e; simp [rowView, variantVal] at e
  | 2, _, harm => cases harm; exact (no_holds run).elim
  | j+3, hj, _ => simp at hj

theorem holds_isClaim (s : Sees t place ref ctx) (small : withdrawnFrom t.body.withdrawals k < 2 ^ 256)
    (hv : Is ctx red Δ v vaultTy vv) (isV : V.Is vv) (ha : Is ctx red Δ a accountTy (accountView t k))
    (hx : Is ctx red Δ x importTy (importView t.sources u)) (h : Holds ctx red Δ (isClaim v a x)) :
    PaysClaim t V (withdrawnFrom t.body.withdrawals k) u := by
  obtain ⟨_, claim, rfl⟩ := is_field (i := 2) hv rfl isV.2.1
  exact holds_claimed s small claim ha hx h

/-- The `importId` the guard computes for a deposit is the one the other ledger would use it up by. -/
theorem gives_objectImportId (s : Sees t place ref ctx) {o : Term} {oid : Digest32} {w : Val} (ho : Is ctx red Δ o .bytes32 (.bytes oid))
    (h : Gives ctx red Δ (objectImportId o) (.ok w)) : ∃ i, w = .bytes i ∧ importId t.body.logId t.body.domainId (.object ⟨oid, 0⟩) = .ok i := by
  have inner := is_record (ctx := ctx) (red := red) (Δ := Δ) (fs := [(importTag, importNameTy)]) (ts := [_]) (vs := [_])
    ⟨⟨_, is_record (fs := [("row", rowNameTy), ("sourceDomainIdHash", .bytes32), ("sourceLogId", .bytes32)]) (ts := [_, _, _]) (vs := [_, _, _])
      ⟨⟨_, is_variant (cs := [("Account", .record [("owner", .bytes32), ("resourceId", .bytes32), ("throughMs", .u64)]), ("Object", objectNameTy),
        ("Unused", .record [("actor", .bytes32), ("importId", .bytes32)])]) (i := 1) (name := "Object") rfl (is_record (fs := [("objectId", .bytes32), ("version", .u64)]) (ts := [_, _]) (vs := [_, _])
        ⟨⟨_, ho⟩, ⟨_, is_u64 (n := 0)⟩, trivial⟩)⟩, ⟨_, is_domain⟩, ⟨_, is_logId⟩, trivial⟩⟩, trivial⟩
  obtain ⟨bs, enc, rfl⟩ := gives_digestOf inner h
  refine ⟨_, rfl, ?_⟩
  rw [s.domain, s.logId] at enc
  have enc : encodeLedgerCbor (fields [("chronolog-ledger/import/v2", fields [("row", (RowName.object ⟨oid, 0⟩).encode),
    ("sourceDomainIdHash", .bytes (sha256 t.body.domainId.toUTF8)), ("sourceLogId", .bytes t.body.logId)])]) = .ok bs := enc
  simp only [importId, enc]
  rfl

theorem holds_returned (s : Sees t place ref ctx) (pairs : t.loaded.outputs.length = t.body.proposedOutputs.length)
    (small : withdrawnFrom t.body.withdrawals k < 2 ^ 256) {st : Term} {sv : Val} {S : Option Noted} (hv : Is ctx red Δ v vaultTy vv) (isV : V.Is vv)
    (hi : Is ctx red Δ vault .bytes32 (.bytes id)) (ha : Is ctx red Δ a accountTy (accountView t k)) (hs : Is ctx red Δ st (.option stateTy) sv)
    (isS : OptIs Noted.Is S sv) (h : Holds ctx red Δ (returned v vault a st)) : Returns t place ref id V (withdrawnFrom t.body.withdrawals k) S := by
  obtain ⟨one, h⟩ := holds_and2 h
  have len := holds_len is_inputs one
  rw [s.inputs, List.length_map] at len
  obtain ⟨o, only_⟩ := List.length_eq_one_iff.mp len
  obtain ⟨y, e, h⟩ := holds_has (is_at is_inputs is_u64) h
  have : y = objectView o := by
    rw [s.inputs, only_] at e
    simpa [someVal] using e.symm
  subst this
  obtain ⟨guarded, y, dec, ok, under, h⟩ := holds_objectSays s is_bound (k := 0) rfl h
  obtain ⟨m, isM⟩ := Deposit.read (d := 30) ok
  have inM := is_bound (ctx := ctx) (red := red) (Δ := under :: (objectTy, objectView o) :: Δ) (p := (depositTy, y))
  have inO := (is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (objectTy, objectView o))).inside [(depositTy, y), under]
  obtain ⟨e3, same, enough, h⟩ := holds_all h
  obtain ⟨_, i0, n0⟩ := is_field (i := 0) inM rfl isM.1
  obtain ⟨_, i1, n1⟩ := is_field (i := 1) inM rfl isM.2.1
  obtain ⟨_, i3, n3⟩ := is_field (i := 3) inM rfl isM.2.2.2
  cases n1; cases n3
  obtain ⟨_, asset, rfl⟩ := is_field (i := 0) hv rfl isV.1
  obtain ⟨_, claim, rfl⟩ := is_field (i := 2) hv rfl isV.2.1
  obtain ⟨_, away, isA⟩ := is_field (i := 1) hv rfl isV.2.2.2.2.1
  obtain ⟨n, enough⟩ := holds_exact s pairs (asset.inside [_, _, _])
    ((is_get (i := 5) ha rfl (v := amountBytes (withdrawnFrom t.body.withdrawals k)) (by shows)).inside [_, _, _]) small i0 n0 i1 same enough
  refine ⟨o, m, only_, ⟨guarded, y, dec, isM⟩, holds_eq_bytes i3 (hi.inside [_, _, _]) e3, n, enough, ?_⟩
  rcases is_matchOpt okNe (hs.inside [_, _, _]) h with ⟨rfl, h⟩ | ⟨z, rfl, h⟩
  · cases S with
    | some _ => obtain ⟨_, e, _⟩ := isS; cases e
    | none =>
      have := holds_len is_imports h
      rw [s.imports, List.length_map] at this
      exact List.eq_nil_of_length_eq_zero this
  · cases S with
    | none => cases isS
    | some S =>
      obtain ⟨_, e, isS⟩ := isS
      cases e
      obtain ⟨u, acts, h⟩ := holds_theImport s h
      obtain ⟨here, h⟩ := holds_and2 h
      have hx := is_bound (ctx := ctx) (red := red) (Δ := (stateTy, z) :: (depositTy, y) :: under :: (objectTy, objectView o) :: Δ) (p := (importTy, importView t.sources u))
      obtain ⟨src, state⟩ := holds_fromState hx (away.inside [_, _, _, _, _]) isA is_bound' isS here
      obtain ⟨w, e, h⟩ := holds_only (is_get (i := 3) hx rfl (v := rowView u.carried.row) (by shows)) (k := 2) (name := "Unused") rfl h
      cases hr : u.carried.row with
      | unused act iid =>
        rw [hr] at e
        obtain ⟨_, rfl⟩ := variantVal_inj e
        obtain ⟨actor, unused_⟩ := holds_and2 h
        have inU := is_bound (ctx := ctx) (red := red) (Δ := (importTy, importView t.sources u) :: (stateTy, z) :: (depositTy, y) :: under :: (objectTy, objectView o) :: Δ)
          (p := (.record [("actor", .bytes32), ("importId", .bytes32)], fields [("actor", .bytes act), ("importId", .bytes iid)]))
        have who := holds_eq_bytes (is_get (i := 0) inU rfl (by simp [fields, CborVal.field?] <;> rfl)) (claim.inside [_, _, _, _, _, _]) actor
        obtain ⟨w, g, e⟩ := holds_eq_gives (is_get (i := 1) (v := .bytes iid) inU rfl (by simp [fields, CborVal.field?])) unused_
        obtain ⟨i, rfl, named⟩ := gives_objectImportId s (is_get (i := 3) (v := .bytes o.ref.objectId) (inO.inside [_, _, _]) rfl (by shows)) g
        have := agrees_bytes e rfl rfl
        subst this
        exact ⟨u, iid, acts, src, state, by rw [hr, who], named⟩
      | _ => rw [hr] at e; simp [rowView, variantVal] at e

/-- **What a payout rests on**, when the guard accepts it. -/
theorem accepts_pays (s : Sees t place ref ctx) (pairs : t.loaded.outputs.length = t.body.proposedOutputs.length)
    (small : withdrawnFrom t.body.withdrawals k < 2 ^ 256) (hv : Is ctx red Δ v vaultTy vv) (isV : V.Is vv)
    (hi : Is ctx red Δ vault .bytes32 (.bytes id)) (ha : Is ctx red Δ a accountTy (accountView t k)) (h : CRL.Accepts ctx red Δ (pays v vault a)) :
    Alone t k V.asset ∧ Backed t place ref id V (withdrawnFrom t.body.withdrawals k) := by
  obtain ⟨r1, r2, r3⟩ := accepts_rules h
  obtain ⟨_, asset, rfl⟩ := is_field (i := 0) hv rfl isV.1
  obtain ⟨_, away, isA⟩ := is_field (i := 1) hv rfl isV.2.2.2.2.1
  obtain ⟨_, closing, isC⟩ := is_field (i := 3) hv rfl isV.2.2.2.2.2
  have r2 : Holds ctx red Δ (matchOpt (get v 3) yes fun c => Build.not (before v c)) := r2
  constructor
  · obtain ⟨res, deltas_, others⟩ := holds_all r1
    refine ⟨holds_eq_bytes (is_get (i := 4) ha rfl (by shows)) asset res, ?_, fun j hj => ?_⟩
    · have := holds_len is_deltas deltas_
      rw [s.deltas, List.length_map] at this
      exact List.eq_nil_of_length_eq_zero this
    · obtain ⟨p, h⟩ := holds_every is_accounts others (accountView t j) (by rw [s.accounts]; exact List.mem_map.mpr ⟨j, hj, rfl⟩)
      have inA := is_bound (ctx := ctx) (red := red) (Δ := p :: Δ) (p := (accountTy, accountView t j))
      rcases holds_or2 h with h | h
      · have := holds_eq_bytes (is_get (i := 5) (v := amountBytes (withdrawnFrom t.body.withdrawals j)) inA rfl (by shows)) is_u256 h
        have : asNat (.bytes (bigEndian 32 (withdrawnFrom t.body.withdrawals j))) = asNat (.bytes (bigEndian 32 0)) := by rw [this]
        rw [asNat_u256, asNat_u256] at this
        exact .inl (by simpa using this)
      · obtain ⟨one, two⟩ := holds_and2 h
        exact .inr (Prod.ext (holds_eq_bytes (is_get (i := 2) inA rfl (by shows)) ((is_get (i := 2) ha rfl (by shows)).push2) one)
          (holds_eq_bytes (is_get (i := 4) inA rfl (by shows)) ((is_get (i := 4) ha rfl (by shows)).push2) two))
  · unfold Backed
    have r3 : Holds ctx red Δ (matchOpt (get v 3) (and2 (eq (len inputs) (u64 0)) (theImport fun x => and2 (known x (get v 1)) (isExit v vault a x))) fun c =>
        ite (eq (len inputs) (u64 0)) (has (get c 1) fun s => theImport fun x => and2 (fromState x (get v 1) s) (or2 (isExit v vault a x) (isClaim v a x)))
          (returned v vault a (get c 1))) := r3
    have empty : ∀ {Δ : Scope}, Holds ctx red Δ (eq (len inputs) (u64 0)) → t.loaded.inputs = [] := fun h => by
      have := holds_len is_inputs h
      rw [s.inputs, List.length_map] at this
      exact List.eq_nil_of_length_eq_zero this
    rcases is_matchOpt okNe closing r3 with ⟨rfl, h⟩ | ⟨cv, rfl, h⟩
    · cases hc : V.closing with
      | some _ => rw [hc] at isC; obtain ⟨_, e, _⟩ := isC; cases e
      | none =>
        obtain ⟨none_, h⟩ := holds_and2 h
        obtain ⟨u, acts, h⟩ := holds_theImport s h
        obtain ⟨k, exit_⟩ := holds_and2 h
        have hx := is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (importTy, importView t.sources u))
        exact ⟨empty none_, u, acts, holds_known hx away.push isA k, holds_isExit s pairs small hv.push isV hi.push ha.push hx exit_⟩
    · cases hc : V.closing with
      | none => rw [hc] at isC; cases isC
      | some C =>
        rw [hc] at isC
        obtain ⟨_, e, isC⟩ := isC
        cases e
        have inC := is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (closingTy, cv))
        obtain ⟨sv, st, isS⟩ := is_field (i := 1) inC rfl isC.2
        refine ⟨?_, ?_⟩
        · rcases is_matchOpt okNe closing r2 with ⟨e, _⟩ | ⟨_, e, h⟩
          · cases e
          · cases e
            have := gives_before s hv.push isV inC isC (holds_not h)
            simpa using this.symm
        · rcases gives_ite okNe h with ⟨none_, h⟩ | ⟨_, h⟩
          · obtain ⟨z, rfl, h⟩ := holds_has st h
            cases hs : C.state with
            | none => rw [hs] at isS; cases isS
            | some S =>
              rw [hs] at isS
              obtain ⟨_, e, isS⟩ := isS
              cases e
              obtain ⟨u, acts, h⟩ := holds_theImport s h
              obtain ⟨here, h⟩ := holds_and2 h
              have hx := is_bound (ctx := ctx) (red := red) (Δ := (stateTy, z) :: (closingTy, cv) :: Δ) (p := (importTy, importView t.sources u))
              obtain ⟨src, state⟩ := holds_fromState hx (away.inside [_, _, _]) isA is_bound' isS here
              refine .inl ⟨empty none_, u, by rw [state], acts, src, ?_⟩
              exact (holds_or2 h).imp (holds_isExit s pairs small (hv.inside [_, _, _]) isV (hi.inside [_, _, _]) (ha.inside [_, _, _]) hx)
                (holds_isClaim s small (hv.inside [_, _, _]) isV (ha.inside [_, _, _]) hx)
          · exact .inr (holds_returned s pairs small hv.push isV hi.push ha.push st isS h)
end payout

/-! ## Messages, new vaults and peers -/

theorem amount_known {n : Nat} {x : Val} (h : AmountIs n x) : asNat x = some n := by
  obtain ⟨b, rfl, rfl⟩ := h
  rfl

/-- An account whose object is `id` is the account of the object `id`. -/
theorem holds_accountOf {a b : Term} {k : AccountKey} {id : Digest32} {σ : Ty} (ha : Is ctx red Δ a accountTy (accountView t k))
    (hb : Is ctx red Δ b σ (.bytes id)) (h : Holds ctx red Δ (is (get a 1) b)) : k.1 = objectPrincipal id := by
  obtain ⟨z, e, h⟩ := holds_is (is_get (i := 1) ha rfl (v := optVal (fun o : VersionedObject => .bytes o.ref.objectId) (owningObject t.loaded k.1)) (by shows)) hb h
  cases ho : owningObject t.loaded k.1 with
  | none => rw [ho] at e; cases e
  | some o =>
    rw [ho] at e
    have : z = .bytes o.ref.objectId := by simpa [optVal, someVal] using e.symm
    subst this
    have owns := List.find?_some ho
    simp only [Bool.and_eq_true, decide_eq_true_eq] at owns
    rw [← owns.2, agrees_bytes h rfl rfl]

section messages
variable {a d : Term} {o : VersionedObject} {q : ProposedObject} {dv : Val}

theorem holds_bare (ho : Is ctx red Δ a outputTy (outputView o q)) (h : Holds ctx red Δ (bare a)) : o.resources = [] ∧ o.capability = none := by
  obtain ⟨none_, cap⟩ := holds_and2 h
  have := holds_len (is_get (i := 7) ho rfl (v := .array (o.resources.map entryView)) (by shows)) none_
  rw [List.length_map] at this
  refine ⟨List.eq_nil_of_length_eq_zero this, ?_⟩
  have := (is_get (i := 3) (v := .bool o.capability.isSome) ho rfl (by shows)).gives (holds_not cap)
  simpa using this.symm

theorem holds_isFresh (ho : Is ctx red Δ a outputTy (outputView o q)) (h : Holds ctx red Δ (isFresh a)) : ∀ j, q.identity ≠ .successor j := by
  obtain ⟨x, e, _⟩ := holds_only (is_get (i := 4) ho rfl (v := identityView q.identity) (by shows)) (k := 0) (name := "Fresh") rfl h
  intro j hq
  rw [hq] at e
  simp [identityView, variantVal] at e

theorem holds_goesOn (s : Sees t place ref ctx) {k : Nat} {tag : String} {τ : Ty}
    (case : [("Deposit", depositTy), ("Exit", exitTy), ("Handover", handoverTy), ("Peer", peerTy), ("Vault", vaultTy)][k]? = some (tag, τ))
    (ho : Is ctx red Δ a outputTy (outputView o q)) (h : Holds ctx red Δ (goesOn a k)) : Continues t ref q tag := by
  obtain ⟨x, e, h⟩ := holds_only (is_get (i := 4) ho rfl (v := identityView q.identity) (by shows)) (k := 1) (name := "Successor") rfl h
  cases hq : q.identity with
  | successor j =>
    rw [hq] at e
    obtain ⟨_, rfl⟩ := variantVal_inj e
    obtain ⟨y, e, h⟩ := holds_has (is_at is_inputs is_bound) h
    rw [s.inputs, List.getElem?_map] at e
    cases hown : t.loaded.inputs[j]? with
    | none => rw [hown] at e; cases e
    | some own =>
      rw [hown] at e
      cases e
      obtain ⟨guarded, y, dec, _⟩ := holds_objectSays s is_bound case h
      exact ⟨j, own, hq, hown, guarded, y, dec, trivial⟩
  | _ => rw [hq] at e; simp [identityView, variantVal] at e

theorem accepts_announced (s : Sees t place ref ctx) {sound truth : Term} (ho : Is ctx red Δ a outputTy (outputView o q))
    (h : CRL.Accepts ctx red Δ (announced a sound truth)) :
    Alone.Message t ref o q ∧ Holds ctx red Δ sound ∧ CRL.Accepts ctx red Δ truth := by
  rcases gives_ite doneNe h with ⟨_, h⟩ | ⟨shape, h⟩
  · exact (no_reject h).elim
  obtain ⟨bare_, sound_, fresh⟩ := holds_all (fails_not shape)
  rcases gives_ite doneNe h with ⟨one, h⟩ | ⟨_, h⟩
  · refine ⟨?_, sound_, h⟩
    obtain ⟨res, cap⟩ := holds_bare ho bare_
    refine ⟨res, cap, holds_isFresh ho fresh, ?_⟩
    have is := is_outputs (ctx := ctx) (red := red) (Δ := Δ)
    rw [s.outputs] at is
    obtain ⟨_, one⟩ := one
    obtain ⟨_, _, y, z, gy, gz, e⟩ := inv_eq one
    cases (is_u64 [] _ _ gz).2
    obtain ⟨m, rfl, ge⟩ := count_ge (fun p : VersionedObject × ProposedObject => guardedB ref p.1.ownership) is (fun ⟨o, q⟩ _ hp p => by
      have inO := is_bound (ctx := ctx) (red := red) (Δ := p :: Δ) (p := (outputTy, outputView o q))
      exact guarded_passes (is_get (i := 6) inO rfl (by shows)) (s.self ▸ is_self) (guardedB_of hp)) ⟨_, gy⟩
    have := valEq_uint (d := 32) (x := m) (by simpa only [CborVal.bool.injEq] using e.symm)
    simp only [CborVal.uint.injEq] at this
    have : m = 1 := this.symm
    subst this
    rcases ge with ge | ge
    · exact ge
    · omega
  · exact (no_reject h).elim

theorem holds_settlesNothing (s : Sees t place ref ctx) (h : Holds ctx red Δ settlesNothing) : ∀ x ∈ t.loaded.outputs.zip t.body.proposedOutputs, x.2.allocatedTo = none := by
  intro x mem
  obtain ⟨p, h⟩ := holds_every is_outputs h (outputView x.1 x.2) (by rw [s.outputs]; exact List.mem_map.mpr ⟨x, mem, rfl⟩)
  have := holds_isNone (is_get (i := 0) (is_bound (ctx := ctx) (red := red) (Δ := p :: Δ) (p := (outputTy, outputView x.1 x.2))) rfl (v := optVal .uint x.2.allocatedTo) (by shows)) h
  cases e : x.2.allocatedTo with
  | none => rfl
  | some _ => rw [e] at this; simp [optVal, someVal] at this

theorem accepts_deposited (s : Sees t place ref ctx) {m : Deposit} (hd : Is ctx red Δ d depositTy dv) (isM : m.Is dv)
    (h : CRL.Accepts ctx red Δ (deposited d)) : TakenIn t ref m := by
  obtain ⟨open_, paid⟩ := accepts_rules h
  obtain ⟨free, paid⟩ := holds_and2 (show Holds ctx red Δ (and2 settlesNothing _) from paid)
  obtain ⟨_, i3, n3⟩ := is_field (i := 3) hd rfl isM.2.2.2
  obtain ⟨_, i0, n0⟩ := is_field (i := 0) hd rfl isM.1
  cases n3
  have open_ : Holds ctx red Δ (any refs fun r => and2 (eq (get r 3) (get d 3)) (objectSays r 4 fun v => isNone (get v 3))) := open_
  refine ⟨holds_settlesNothing s free, ?_, ?_⟩
  · obtain ⟨y, hy, p, h⟩ := holds_any is_refs open_
    rw [s.refs] at hy
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hy
    obtain ⟨here, h⟩ := holds_and2 h
    have inO := is_bound (ctx := ctx) (red := red) (Δ := p :: Δ) (p := (objectTy, objectView o))
    obtain ⟨guarded, y, dec, ok, under, h⟩ := holds_objectSays s inO (k := 4) rfl h
    obtain ⟨v, isV⟩ := Vault.read (d := 26) ok
    have inV := is_bound (ctx := ctx) (red := red) (Δ := under :: (objectTy, objectView o) :: p :: Δ) (p := (vaultTy, y))
    obtain ⟨_, c, isC⟩ := is_field (i := 3) inV rfl isV.2.2.2.2.2
    refine ⟨o, ho, v, ⟨guarded, y, dec, isV⟩, holds_eq_bytes (is_get (i := 3) inO rfl (by shows)) i3.push2 here, ?_⟩
    have := holds_isNone c h
    subst this
    cases hc : v.closing with
    | none => rfl
    | some _ => rw [hc] at isC; obtain ⟨_, e, _⟩ := isC; cases e
  · have paid : Holds ctx red Δ (any refs fun r => and2 (eq (get r 3) (get d 3)) (objectSays r 4 fun v => any accounts fun a => all [is (get a 1) (get d 3),
      eq (get a 4) (get v 0), eq (get a 5) (u256 0), eq (get a 3) (get d 0), has (add (get a 0) (get d 0)) fun n => le n (get v 4)])) := paid
    obtain ⟨y, hy, p, h⟩ := holds_any is_refs paid
    rw [s.refs] at hy
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hy
    obtain ⟨here, h⟩ := holds_and2 h
    have inO := is_bound (ctx := ctx) (red := red) (Δ := p :: Δ) (p := (objectTy, objectView o))
    obtain ⟨guarded, y, dec, ok, under, h⟩ := holds_objectSays s inO (k := 4) rfl h
    obtain ⟨v, isV⟩ := Vault.read (d := 26) ok
    have inV := is_bound (ctx := ctx) (red := red) (Δ := under :: (objectTy, objectView o) :: p :: Δ) (p := (vaultTy, y))
    obtain ⟨_, asset, rfl⟩ := is_field (i := 0) inV rfl isV.1
    obtain ⟨_, limit, nl⟩ := is_field (i := 4) inV rfl isV.2.2.1
    obtain ⟨x, hx, p', h⟩ := holds_any is_accounts h
    rw [s.accounts] at hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    have inA := is_bound (ctx := ctx) (red := red) (Δ := p' :: (vaultTy, y) :: under :: (objectTy, objectView o) :: p :: Δ) (p := (accountTy, accountView t k))
    obtain ⟨own, res, none_, in_, fits⟩ := holds_all h
    have i3' := i3.inside [(accountTy, accountView t k), p', (vaultTy, y), under, (objectTy, objectView o), p]
    have i0' := i0.inside [(accountTy, accountView t k), p', (vaultTy, y), under, (objectTy, objectView o), p]
    refine ⟨o, ho, v, k, ⟨guarded, y, dec, isV⟩, holds_eq_bytes (is_get (i := 3) inO rfl (by shows)) i3.push2 here,
      ⟨hk, holds_accountOf inA i3' own, holds_eq_bytes (is_get (i := 4) inA rfl (by shows)) (asset.inside [_, _]) res⟩, ?_, ?_, ?_⟩
    · have := holds_eq_bytes (is_get (i := 5) (v := amountBytes (withdrawnFrom t.body.withdrawals k)) inA rfl (by shows)) is_u256 none_
      have : asNat (.bytes (bigEndian 32 (withdrawnFrom t.body.withdrawals k))) = asNat (.bytes (bigEndian 32 0)) := by rw [this]
      rw [asNat_u256, asNat_u256] at this
      simpa using this
    · refine agrees_amount (holds_eq (is_get (i := 3) (v := amountBytes (paidInto (t.body.proposedOutputs.flatMap (·.credits)) k)) inA rfl (by shows)) i0' in_) ⟨_, rfl, ?_⟩ n0
      exact Option.some.inj (asNat_u256 _)
    · obtain ⟨b, rfl, n0⟩ := n0
      obtain ⟨n, e, h⟩ := holds_has (is_add_amounts (is_get (i := 0) (v := amountBytes (balanceOf t.accounts k)) inA rfl (by shows)) i0') fits
      split at e
      · rename_i small
        cases e
        have := holds_le is_bound (limit.inside [_, _, _]) (asNat_u256 _) (amount_known nl) h
        rw [Nat.mod_eq_of_lt small, n0, fromBigEndian_bigEndian] at this
        exact this
      · cases e

theorem accepts_burned (s : Sees t place ref ctx) {m : Exit} (hd : Is ctx red Δ d exitTy dv) (isM : m.Is dv)
    (h : CRL.Accepts ctx red Δ (burned d)) : m.amount ≤ quantityOf m.claim (burnsOf t.body.resourceDeltas) := by
  obtain ⟨_, i1, n1⟩ := is_field (i := 1) hd rfl isM.2.1
  obtain ⟨_, i0, n0⟩ := is_field (i := 0) hd rfl isM.1
  cases n1
  have h := accepts_rules h
  obtain ⟨_, h⟩ := holds_and2 h
  obtain ⟨_, h⟩ := h
  obtain ⟨_, _, y, z, gy, gz, e⟩ := inv_eq h
  cases (i0 [] _ _ gz).2
  have is := is_deltas (ctx := ctx) (red := red) (Δ := Δ)
  rw [s.deltas] at is
  obtain ⟨b, rfl, le⟩ := total_le (fun x : ResourceDelta => if x.mint = false ∧ x.entry.resourceId = m.claim then x.entry.quantity else 0) is (fun x _ p w g => by
    have inD := is_bound (ctx := ctx) (red := red) (Δ := p :: Δ) (p := (deltaTy, deltaView x))
    have inE := is_get (i := 2) inD rfl (v := entryView x.entry) (by shows)
    rcases gives_ite okNe g with ⟨which, g⟩ | ⟨_, g⟩
    · obtain ⟨res, burn⟩ := holds_and2 which
      have res := holds_eq_bytes (is_get (i := 1) inE rfl (by shows)) i1.push2 res
      obtain ⟨_, e, _⟩ := holds_only (is_get (i := 1) inD rfl (v := variantVal (if x.mint then "Mint" else "Burn") unitVal) (by shows)) (k := 0) (name := "Burn") rfl burn
      have : x.mint = false := by
        cases hm : x.mint with
        | false => rfl
        | true => rw [hm] at e; simp [variantVal] at e
      cases (is_get (i := 0) (v := amountBytes x.entry.quantity) inE rfl (by shows)).gives g
      exact ⟨_, asNat_u256 _, by rw [ite_eq_left ⟨this, res⟩]; exact Nat.mod_le _ _⟩
    · cases is_u256.gives g
      exact ⟨_, asNat_u256 _, by simp⟩) ⟨_, gy⟩
  have := agrees_amount (by simpa using e.symm) ⟨b, rfl, rfl⟩ n0
  rw [← this]
  refine Nat.le_trans le (Nat.le_of_eq ?_)
  clear is le e gy h s
  induction t.body.resourceDeltas with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, burnsOf, quantityOf]
    cases hm : x.mint <;> simp [hm]

theorem accepts_opened (s : Sees t place ref ctx) {v : Vault} (ho : Is ctx red Δ a outputTy (outputView o q)) (hd : Is ctx red Δ d vaultTy dv) (isV : v.Is dv)
    (h : CRL.Accepts ctx red Δ (opened a d)) :
    0 < v.limit ∧ (((∀ j, q.identity ≠ .successor j) ∧ v.closing = none ∧ v.away.base = none) ∨ Continues t ref q "Vault") := by
  obtain ⟨_, some_, how⟩ := holds_all (accepts_rules h)
  obtain ⟨_, limit, nl⟩ := is_field (i := 4) hd rfl isV.2.2.1
  refine ⟨holds_lt is_u256 limit (asNat_u256 0) (amount_known nl) some_, (holds_or2 how).imp (fun h => ?_) (holds_goesOn s rfl ho)⟩
  obtain ⟨fresh, c, b⟩ := holds_all h
  obtain ⟨_, ic, isC⟩ := is_field (i := 3) hd rfl isV.2.2.2.2.2
  obtain ⟨_, away, isA⟩ := is_field (i := 1) hd rfl isV.2.2.2.2.1
  obtain ⟨_, ib, isB⟩ := is_field (i := 0) away rfl isA.2.2.2.2
  refine ⟨holds_isFresh ho fresh, ?_, ?_⟩
  · have := holds_isNone ic c
    subst this
    cases hc : v.closing with
    | none => rfl
    | some _ => rw [hc] at isC; obtain ⟨_, e, _⟩ := isC; cases e
  · have := holds_isNone ib b
    subst this
    cases hb : v.away.base with
    | none => rfl
    | some _ => rw [hb] at isB; obtain ⟨_, e, _⟩ := isB; cases e
end messages

/-! ## Acceptance, at each place

One lemma a place. The program refuses every other place, so another one costs these nothing. -/

section accepts
variable {τ : Ty} (ok : conforms bridgeDatumTy ctx.targetDatumVal = true)
  (h : Res ctx unitTy [unitTy, bridgeDatumTy] [ctx.redeemerVal, ctx.targetDatumVal] (body 2) τ (.done .accept))
include ok h

omit ok in
private theorem runs : CRL.Accepts ctx unitTy [(unitTy, ctx.redeemerVal), (bridgeDatumTy, ctx.targetDatumVal)] body := ⟨_, h⟩
omit h ok in
private theorem is_datum : Is ctx unitTy [(unitTy, ctx.redeemerVal), (bridgeDatumTy, ctx.targetDatumVal)] (bound 0) bridgeDatumTy ctx.targetDatumVal :=
  (is_bound (Δ := []) (p := (bridgeDatumTy, ctx.targetDatumVal))).push

/-- **Consuming** something the guard owns. -/
theorem accepts_input {i : Nat} (s : Sees t (.input i) ref ctx) : Consumed t i ref ctx.targetDatumVal := by
  have it := is_target (ctx := ctx) (red := unitTy) (Δ := [(unitTy, ctx.redeemerVal), (bridgeDatumTy, ctx.targetDatumVal)])
  rw [s.target] at it
  have h := gives_case doneNe it (k := 1) rfl (by decide) (runs h) rfl
  have hd := (is_datum (ctx := ctx)).push (p := (Ty.u64, CborVal.uint i))
  have hi := is_bound (ctx := ctx) (red := unitTy) (Δ := [(unitTy, ctx.redeemerVal), (bridgeDatumTy, ctx.targetDatumVal)]) (p := (.u64, .uint i))
  obtain ⟨k, name, σ, y, arm, e, hk, harm, run⟩ := gives_cases doneNe hd h
  rw [e] at ok ⊢
  match k, hk, harm with
  | 0, hk, harm =>
    cases hk; cases harm
    obtain ⟨m, isM⟩ := Deposit.read (d := 30) (conforms_case (d := 32) ok rfl)
    have run : Holds ctx unitTy _ (any accounts fun a => and2 (is (get a 1) (get (bound _) 3)) (lt (u256 0) (get a 5))) := accepts_rules run
    obtain ⟨_, i3, n3⟩ := is_field (i := 3) (is_bound (ctx := ctx) (red := unitTy) (p := (depositTy, y))
      (Δ := [(.u64, .uint i), (unitTy, ctx.redeemerVal), (bridgeDatumTy, ctx.targetDatumVal)])) rfl isM.2.2.2
    cases n3
    obtain ⟨x, hx, p, h⟩ := holds_any is_accounts run
    rw [s.accounts] at hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨own, some_⟩ := holds_and2 h
    refine .deposit m isM ⟨a, ha, holds_accountOf is_bound i3.push2 own, ?_⟩
    have := holds_lt is_u256 (is_get (i := 5) (v := amountBytes (withdrawnFrom t.body.withdrawals a)) (is_bound (p := (accountTy, accountView t a))) rfl (by shows))
      (asNat_u256 0) (asNat_u256 _) some_
    omega
  | 1, _, harm | 2, _, harm => cases harm; exact (no_reject run).elim
  | 3, hk, harm =>
    cases hk; cases harm
    obtain ⟨p, isP⟩ := Peer.read (d := 28) (conforms_case (d := 32) ok rfl)
    exact .peer p isP (accepts_peerMoves s hi.push is_bound isP run)
  | 4, hk, harm =>
    cases hk; cases harm
    obtain ⟨v, isV⟩ := Vault.read (d := 26) (conforms_case (d := 32) ok rfl)
    exact .vault v isV (accepts_moves s hi.push is_bound isV run)
  | k+5, hk, _ => simp at hk

/-- **Creating** something the guard judges. -/
theorem accepts_output {i : Nat} (s : Sees t (.output i) ref ctx) :
    ∃ o q, (t.loaded.outputs.zip t.body.proposedOutputs)[i]? = some (o, q) ∧ Created t ref o q ctx.targetDatumVal := by
  have it := is_target (ctx := ctx) (red := unitTy) (Δ := [(unitTy, ctx.redeemerVal), (bridgeDatumTy, ctx.targetDatumVal)])
  rw [s.target] at it
  have h := gives_case doneNe it (k := 2) rfl (by decide) (runs h) rfl
  have hi := is_bound (ctx := ctx) (red := unitTy) (Δ := [(unitTy, ctx.redeemerVal), (bridgeDatumTy, ctx.targetDatumVal)]) (p := (.u64, .uint i))
  rcases is_matchOpt doneNe (is_at is_outputs hi) h with ⟨_, h⟩ | ⟨x, ex, h⟩
  · exact (no_reject h).elim
  rw [s.outputs, List.getElem?_map] at ex
  cases ho : (t.loaded.outputs.zip t.body.proposedOutputs)[i]? with
  | none => rw [ho] at ex; cases ex
  | some p =>
    obtain ⟨o, q⟩ := p
    rw [ho] at ex
    cases ex
    refine ⟨o, q, rfl, ?_⟩
    have hd := (is_datum (ctx := ctx)).push2 (p := (outputTy, outputView o q)) (q := (Ty.u64, CborVal.uint i))
    have hO := (is_bound (ctx := ctx) (red := unitTy) (p := (outputTy, outputView o q))
      (Δ := [(.u64, .uint i), (unitTy, ctx.redeemerVal), (bridgeDatumTy, ctx.targetDatumVal)]))
    obtain ⟨k, name, σ, y, arm, e, hk, harm, run⟩ := gives_cases doneNe hd h
    rw [e] at ok ⊢
    match k, hk, harm with
    | 0, hk, harm =>
      cases hk; cases harm
      obtain ⟨m, isM⟩ := Deposit.read (d := 30) (conforms_case (d := 32) ok rfl)
      have inM := is_bound (ctx := ctx) (red := unitTy) (p := (depositTy, y))
        (Δ := [(outputTy, outputView o q), (.u64, .uint i), (unitTy, ctx.redeemerVal), (bridgeDatumTy, ctx.targetDatumVal)])
      obtain ⟨alone, some_, truth⟩ := accepts_announced s hO.push run
      obtain ⟨_, i0, n0⟩ := is_field (i := 0) inM rfl isM.1
      exact .deposit m isM alone (holds_lt is_u256 i0 (asNat_u256 0) (amount_known n0) some_) (accepts_deposited s is_bound isM truth)
    | 1, hk, harm =>
      cases hk; cases harm
      obtain ⟨m, isM⟩ := Exit.read (d := 30) (conforms_case (d := 32) ok rfl)
      have inM := is_bound (ctx := ctx) (red := unitTy) (p := (exitTy, y))
        (Δ := [(outputTy, outputView o q), (.u64, .uint i), (unitTy, ctx.redeemerVal), (bridgeDatumTy, ctx.targetDatumVal)])
      obtain ⟨alone, some_, truth⟩ := accepts_announced s hO.push run
      obtain ⟨_, i0, n0⟩ := is_field (i := 0) inM rfl isM.1
      exact .exit m isM alone (holds_lt is_u256 i0 (asNat_u256 0) (amount_known n0) some_) (accepts_burned s is_bound isM truth)
    | 2, hk, harm =>
      cases hk; cases harm
      obtain ⟨m, isM⟩ := Handover.read (d := 30) (conforms_case (d := 32) ok rfl)
      have inM := is_bound (ctx := ctx) (red := unitTy) (p := (handoverTy, y))
        (Δ := [(outputTy, outputView o q), (.u64, .uint i), (unitTy, ctx.redeemerVal), (bridgeDatumTy, ctx.targetDatumVal)])
      obtain ⟨alone, differ, truth⟩ := accepts_announced s hO.push run
      refine .handover m isM alone (fun same => ?_) ?_
      · obtain ⟨_, i1, n1⟩ := is_field (i := 1) inM rfl isM.2.1
        obtain ⟨_, i2, n2⟩ := is_field (i := 2) inM rfl isM.2.2
        cases n1; cases n2
        have := fails_eq i1 i2 (holds_not differ)
        simp [valEq, same] at this
      · have truth : Holds ctx unitTy _ (any (const .ctxSigners) fun who => hasRole who handoverRole) := accepts_rules truth
        obtain ⟨x, hx, p, h⟩ := holds_any (xs := ctx.signers.map .bytes) is_signers truth
        obtain ⟨who, hw, rfl⟩ := List.mem_map.mp hx
        exact ⟨who, s.signers ▸ hw, s.caps ▸ holds_hasRole is_bound h⟩
    | 3, hk, harm =>
      cases hk; cases harm
      obtain ⟨_, from_⟩ := holds_and2 (accepts_rules run)
      exact .peer (holds_goesOn s rfl hO.push from_)
    | 4, hk, harm =>
      cases hk; cases harm
      obtain ⟨v, isV⟩ := Vault.read (d := 26) (conforms_case (d := 32) ok rfl)
      obtain ⟨some_, from_⟩ := accepts_opened s hO.push is_bound isV run
      exact .vault v isV some_ from_
    | k+5, hk, _ => simp at hk

/-- **Withdrawing** from an account the guard answers for: only a vault's. -/
theorem accepts_withdrawal {i : Nat} (s : Sees t (.withdrawal i) ref ctx) (pairs : t.loaded.outputs.length = t.body.proposedOutputs.length)
    (small : ∀ k, withdrawnFrom t.body.withdrawals k < 2 ^ 256) :
    ∃ k o v y, (touchedAccounts t.body)[i]? = some k ∧ owningObject t.loaded k.1 = some o ∧ ctx.targetDatumVal = variantVal "Vault" y ∧ Vault.Is v y ∧
      Alone t k v.asset ∧ Backed t (.withdrawal i) ref o.ref.objectId v (withdrawnFrom t.body.withdrawals k) := by
  have it := is_target (ctx := ctx) (red := unitTy) (Δ := [(unitTy, ctx.redeemerVal), (bridgeDatumTy, ctx.targetDatumVal)])
  rw [s.target] at it
  have h := gives_case doneNe it (k := 5) rfl (by decide) (runs h) rfl
  have hi := is_bound (ctx := ctx) (red := unitTy) (Δ := [(unitTy, ctx.redeemerVal), (bridgeDatumTy, ctx.targetDatumVal)]) (p := (.u64, .uint i))
  rcases is_matchOpt doneNe (is_at is_accounts hi) h with ⟨_, h⟩ | ⟨x, ex, h⟩
  · exact (no_reject h).elim
  rw [s.accounts, List.getElem?_map] at ex
  cases hk : (touchedAccounts t.body)[i]? with
  | none => rw [hk] at ex; cases ex
  | some a =>
    rw [hk] at ex
    cases ex
    have hA := is_bound (ctx := ctx) (red := unitTy) (p := (accountTy, accountView t a))
      (Δ := [(.u64, .uint i), (unitTy, ctx.redeemerVal), (bridgeDatumTy, ctx.targetDatumVal)])
    rcases is_matchOpt doneNe (is_get (i := 1) hA rfl (v := optVal (fun o : VersionedObject => .bytes o.ref.objectId) (owningObject t.loaded a.1)) (by shows)) h
      with ⟨_, h⟩ | ⟨x, ex, h⟩
    · exact (no_reject h).elim
    cases ho : owningObject t.loaded a.1 with
    | none => rw [ho] at ex; cases ex
    | some o =>
      rw [ho] at ex
      cases ex
      have hd := (is_datum (ctx := ctx)).inside [(Ty.bytes32, CborVal.bytes o.ref.objectId), (accountTy, accountView t a), (Ty.u64, CborVal.uint i)]
      have hO := is_bound (ctx := ctx) (red := unitTy) (p := (.bytes32, .bytes o.ref.objectId))
        (Δ := [(accountTy, accountView t a), (.u64, .uint i), (unitTy, ctx.redeemerVal), (bridgeDatumTy, ctx.targetDatumVal)])
      obtain ⟨k, name, σ, y, arm, e, hk', harm, run⟩ := gives_cases doneNe hd h
      match k, hk', harm with
      | 0, _, harm | 1, _, harm | 2, _, harm | 3, _, harm => cases harm; exact (no_reject run).elim
      | 4, hk', harm =>
        cases hk'; cases harm
        rw [e] at ok
        obtain ⟨v, isV⟩ := Vault.read (d := 26) (conforms_case (d := 32) ok rfl)
        obtain ⟨alone, backed⟩ := accepts_pays s pairs (small a) is_bound isV hO.push hA.push2 run
        exact ⟨a, o, v, y, rfl, ho, e, isV, alone, backed⟩
      | k+5, hk', _ => simp at hk'

omit ok in
/-- **Granting** in its name: never. -/
theorem refuses_grant {i : Nat} (s : Sees t (.grant i) ref ctx) : False := by
  have it := is_target (ctx := ctx) (red := unitTy) (Δ := [(unitTy, ctx.redeemerVal), (bridgeDatumTy, ctx.targetDatumVal)])
  rw [s.target] at it
  exact no_reject (gives_case doneNe it (k := 0) rfl (by decide) (runs h) rfl)
omit ok in
/-- **Revoking** in its name: never. It has nothing to revoke. -/
theorem refuses_revocation {i : Nat} (s : Sees t (.revocation i) ref ctx) : False := by
  have it := is_target (ctx := ctx) (red := unitTy) (Δ := [(unitTy, ctx.redeemerVal), (bridgeDatumTy, ctx.targetDatumVal)])
  rw [s.target] at it
  exact no_reject (gives_case doneNe it (k := 4) rfl (by decide) (runs h) rfl)

end accepts

end rules

end ChronologLedger.Bridge
