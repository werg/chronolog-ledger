import ChronologLedger.TreasuryProofs
import ChronologLedger.Hold

/-!
# What a hold guarantees

For every accepted transition that consumes one, whatever else it does: until it expires its payee
signed, and after that all of it goes back to the payer (`hold_settles`).
-/

namespace ChronologLedger

open CRL Build Bridge Kit TreasuryProgram

structure Hold where
  payer : PrincipalId
  payee : PrincipalId
  expiresMs : Nat
def Hold.Is (v : Hold) (x : Val) : Prop := FieldIs x "payer" (BytesIs v.payer) ∧ FieldIs x "payee" (BytesIs v.payee) ∧ FieldIs x "expiresMs" (NatIs v.expiresMs)

namespace HoldProgram

/-- Before it expires the payee decides. From then on all of it goes back to the payer. -/
def HoldSettled (t : CheckedTx) (i : Nat) (own : VersionedObject) (v : Hold) : Prop :=
  (t.effectiveTimeMs < v.expiresMs ∧ v.payee ∈ t.body.requiredSigners) ∨ (v.expiresMs ≤ t.effectiveTimeMs ∧ PaysAll t i own v.payer)

variable {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} {o : VersionedObject} {ref : Digest32}

/-- **Nobody but the payee touches a hold before it expires, and after that it all goes back.** In any
    accepted transition that consumes an object the hold program guards, whatever else it does: its payee
    signed and it had not expired; or it had, and every output allocated to it belongs to the payer alone
    and holds all that it held.

    `known` says the ledger's program under the guard's reference is the hold program. -/
theorem hold_settles (h : transition c s tx = .accepted a) {i : Nat} (ho : a.authorized.loaded.inputs[i]? = some o)
    (guard : o.ownership.program = some ref) (known : (knownTo s tx.body a.authorized.published).program ref = some hold) :
    ∃ d v, decodeLedgerCbor o.datum = .ok d ∧ Hold.Is v d ∧ HoldSettled (seen c s tx a) i o v := by
  obtain ⟨judged, datum⟩ := name_judged h (place := .input i) ho guard
  obtain ⟨ctx, raw, τ, sees, hraw, dec, ok, small, smallOut, res⟩ := ran_sees known judged
  cases datum.symm.trans hraw
  have ok : conformsAt (32+1) holdDatumTy ctx.targetDatumVal = true := ok
  obtain ⟨payer, h2⟩ := read_field ok (name := "payer") (t := .bytes32) (by simp) read_bytes
  obtain ⟨payee, h1⟩ := read_field ok (name := "payee") (t := .bytes32) (by simp) read_bytes
  obtain ⟨n, h0⟩ := read_field ok (name := "expiresMs") (t := .u64) (by simp) read_nat
  refine ⟨_, ⟨payer, payee, n⟩, dec, ⟨h2, h1, h0⟩, ?_⟩
  have run : CRL.Accepts ctx unitTy [(unitTy, ctx.redeemerVal), (holdDatumTy, ctx.targetDatumVal)] body := ⟨_, res⟩
  have it := is_target (ctx := ctx) (red := unitTy) (Δ := [(unitTy, ctx.redeemerVal), (holdDatumTy, ctx.targetDatumVal)])
  rw [sees.target] at it
  have hd : Is ctx unitTy [(.u64, .uint i), (unitTy, ctx.redeemerVal), (holdDatumTy, ctx.targetDatumVal)] (bound 0) holdDatumTy ctx.targetDatumVal :=
    (is_bound (Δ := []) (p := (holdDatumTy, ctx.targetDatumVal))).push2
  obtain ⟨_, i0, rfl⟩ := is_field (i := 0) hd rfl h0
  obtain ⟨_, i1, rfl⟩ := is_field (i := 1) hd rfl h1
  obtain ⟨_, i2, rfl⟩ := is_field (i := 2) hd rfl h2
  have run : CRL.Accepts ctx unitTy [(.u64, .uint i), (unitTy, ctx.redeemerVal), (holdDatumTy, ctx.targetDatumVal)] (settle (bound 0) (bound 2)) :=
    gives_case doneNe it (k := 1) rfl (by decide) run rfl
  rcases gives_ite doneNe run with ⟨early, run⟩ | ⟨late, run⟩
  · exact .inl ⟨sees.now ▸ holds_lt is_now i0 rfl rfl early, sees.signers ▸ holds_signedBy i1 (accepts_rules run)⟩
  · refine .inr ⟨?_, holds_paysAll sees ho (small o (List.mem_of_getElem? ho)) smallOut is_bound i2 (accepts_rules run)⟩
    have := gives_lt is_now i0 rfl rfl late
    rw [sees.now] at this
    simpa using this

end HoldProgram
end ChronologLedger
