import ChronologLedger.VaultPays
import ChronologLedger.EscrowProofs
import ChronologLedger.ImportHistory
import ChronologLedger.Authorization
import ChronologLedger.Genesis

/-!
# What the vault program guarantees

For every accepted transition, whatever else it does, and over every history. `ref` is the reference
of the guard. `Installed` and `Genuine` say that the ledger's program under it is, and stays, the kit's:
`vaultGuard`, whose reference `conformance/golden-vectors.test.ts` compares with the kit's. References
are hashes of programs, so this is where collision resistance enters.

- **Payouts.** `vault_pays`: what stands behind money that leaves a vault. `paid_once`: over a history,
  nothing on another ledger is paid for twice. `vault_covers`: no more leaves than was paid in.
  `never_lent`, `only_backed`: nobody ever has an allowance over a vault's accounts, so `vault_pays` is
  about everything that leaves them.
- **Deposits.** `deposit_backed`: a deposit is announced once, for what was paid in, within the limit.
- **Closing.** `vault_changes`: every way a vault changes. `final_state_stays`: once closing has run out,
  nothing changes it any more. `claim_paid_once`: then a holder is paid what the final state says, once.
- **Committees.** `peer_changes`, `handover_signed`: whom a vault or a peer believes changes only by a
  handover that more than two thirds of the committee it believed signed, for it alone. `era_grows`: each
  counts once. `peers_descend`, `vaults_descend`: they come from nowhere else.

What the vault's *asset account* takes in is not the guard's to say: anyone can pay into any account.
Such a payment is announced to nobody, and counts for the limit of later deposits.
-/

namespace ChronologLedger.Bridge

open CRL

/-- What the ledger keeps under `ref` is the program `g`. -/
def Keeps (g : Program) (ref : Digest32) (s : LedgerState) : Prop := ∀ p, s.programs.lookup ref = some p → p = g

/-- No program the transition publishes takes `ref` from it. The kernel files a program under its hash
    (`published_named`), so this fails only with two programs of one hash. -/
def Spares (g : Program) (ref : Digest32) (a : Accepted) : Prop := ∀ x ∈ a.authorized.published, x.1 = ref → x.2 = g

/-- What the ledger keeps under `ref` is the vault's guard, and stays it. -/
abbrev Installed (ref : Digest32) (s : LedgerState) : Prop := Keeps vaultGuard ref s
abbrev Genuine (ref : Digest32) (a : Accepted) : Prop := Spares vaultGuard ref a

/-- What the predicates of an accepted transition were shown. -/
abbrev seen (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) (a : Accepted) : CheckedTx :=
  checkedView c s tx.body a.prepared a.statements a.authorized

/-! ## The guard ran -/

theorem lookup_put {t : List (Digest32 × Program)} {k r : Digest32} {q p : Program} (h : (put t k q).lookup r = some p) :
    (k = r ∧ p = q) ∨ t.lookup r = some p := by
  unfold put at h
  rw [List.lookup_cons] at h
  split at h
  · rename_i e
    exact .inl ⟨(beq_iff_eq.mp e).symm, (Option.some.inj h).symm⟩
  · refine .inr ?_
    induction t with
    | nil => simp at h
    | cons x xs ih =>
      rename_i ne
      by_cases keep : x.1 = k
      · rw [List.filter_cons_of_neg (by simpa using keep)] at h
        rw [show x = (x.1, x.2) from rfl, List.lookup_cons, keep]
        have : (r == k) = false := ne
        simp only [this]
        exact ih h
      · rw [List.filter_cons_of_pos (by simpa using keep)] at h
        rw [show x = (x.1, x.2) from rfl, List.lookup_cons] at h ⊢
        split
        · rename_i e; rw [e] at h; exact h
        · rename_i e; rw [e] at h; exact ih h

theorem lookup_mem {t : List (Digest32 × Program)} {r : Digest32} {p : Program} (h : t.lookup r = some p) : (r, p) ∈ t := by
  induction t with
  | nil => simp at h
  | cons x xs ih =>
    rw [show x = (x.1, x.2) from rfl, List.lookup_cons] at h
    split at h
    · rename_i e
      cases h
      cases beq_iff_eq.mp e
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

section accepted
variable {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} {ref : Digest32}

/-- What a transition publishes is named by its hash. -/
theorem published_named (h : transition c s tx = .accepted a) : ∀ x ∈ a.authorized.published, x.2.ref = .ok x.1 := by
  have := (accepted_stages h).readOk
  simp only [readStage, bind_ok, require_ok] at this
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, published, hp, _, _, _, _, _, _, h⟩ := this
  simp only [Except.ok.injEq] at h
  rw [← h]
  intro x mem
  obtain ⟨_, _, e⟩ := collect_mem hp mem
  simp only [publish, bind_ok, recode_ok, Except.ok.injEq] at e
  obtain ⟨_, _, _, _, _, named, rfl⟩ := e
  exact named

/-- A program stays installed. -/
theorem keeps_next {g : Program} (here : Keeps g ref s) (genuine : Spares g ref a) (h : transition c s tx = .accepted a) : Keeps g ref a.next := by
  intro p hp
  rw [(accepted_stages h).nextIs] at hp
  simp only [commit] at hp
  have : ∀ {ps : List (Digest32 × Program)} {t : List (Digest32 × Program)}, (∀ x ∈ ps, x.1 = ref → x.2 = g) → (∀ p, t.lookup ref = some p → p = g) →
      ∀ p, (ps.foldl (fun t (r, q) => put t r q) t).lookup ref = some p → p = g := by
    intro ps
    induction ps with
    | nil => intro t _ old p hp; exact old p hp
    | cons x ps ih =>
      intro t named old p hp
      refine ih (fun y hy => named y (List.mem_cons_of_mem _ hy)) (fun q hq => ?_) p hp
      rcases lookup_put hq with ⟨e, rfl⟩ | hq
      · exact named x List.mem_cons_self e
      · exact old q hq
  exact this genuine here p hp

theorem installed_next (here : Installed ref s) (genuine : Genuine ref a) (h : transition c s tx = .accepted a) : Installed ref a.next := keeps_next here genuine h

theorem known_guard {g : Program} (here : Keeps g ref s) (genuine : Spares g ref a) {p : Program}
    (known : (knownTo s tx.body a.authorized.published).program ref = some p) : p = g := by
  simp only [knownTo, Option.or_eq_some_iff] at known
  rcases known with new | ⟨_, old⟩
  · exact genuine _ (lookup_mem new) rfl
  · exact here _ old

theorem typedDatum_conforms {t : Ty} {raw : ByteArray} {code : String} {v : Val} (h : typedDatum t raw code = .ok v) :
    decodeLedgerCbor raw = .ok v ∧ conforms t v = true := by
  simp only [typedDatum, bind_ok, recode_ok, require_ok, pure_ok, Except.ok.injEq] at h
  obtain ⟨_, h, _, ⟨_, ok⟩, rfl⟩ := h
  exact ⟨h, ok⟩

/-- What the kernel shows of an entry says how much it is in 32 bytes. -/
theorem shown_small {d : Nat} {fs : List (String × Ty)} {x : Val} {es : List ResourceEntry} (ok : conformsAt (d+5) (.record fs) x = true)
    (field : ("resources", Ty.vec resourceTy 16) ∈ fs) (is : x.field? "resources" = some (.array (es.map entryView))) : ∀ e ∈ es, e.quantity < 2 ^ 256 := by
  intro e he
  obtain ⟨y, hy, ok⟩ := conforms_field ok field
  rw [is] at hy
  cases hy
  obtain ⟨z, hz, ok⟩ := conforms_field ((conforms_each ok).2 _ (List.mem_map.mpr ⟨e, he, rfl⟩)) (name := "units") (t := .vec .bytes32 16) (by simp)
  have : z = byteStrings e.unitIds := by simpa [entryView, fields, CborVal.field?] using hz.symm
  subst this
  have few := (conforms_each ok).1
  rw [List.length_map] at few
  cases holds : e.holding with
  | amount n => simp [ResourceEntry.quantity, holds]
  | units us =>
    have : us.length ≤ 16 := by simpa [ResourceEntry.unitIds, holds] using few
    simp only [ResourceEntry.quantity, holds]
    omega

/-- Where a program judged, it ran on what the kernel shows, and accepted. -/
theorem ran_sees {p : Program} (known : (knownTo s tx.body a.authorized.published).program ref = some p) {place : PredicateTarget}
    (j : Judged c s tx a place ref) :
    ∃ ctx raw τ, Sees (seen c s tx a) place ref ctx ∧ targetDatum (seen c s tx a) place = .ok raw ∧ decodeLedgerCbor raw = .ok ctx.targetDatumVal ∧
      conforms p.datumTy ctx.targetDatumVal = true ∧ (∀ o ∈ a.authorized.loaded.inputs, ∀ e ∈ o.resources, e.quantity < 2 ^ 256) ∧
      (∀ p ∈ a.authorized.loaded.outputs.zip tx.body.proposedOutputs, ∀ e ∈ p.1.resources, e.quantity < 2 ^ 256) ∧
      Res ctx p.redeemerTy [p.redeemerTy, p.datumTy] [ctx.redeemerVal, ctx.targetDatumVal] p.body τ (.done .accept) := by
  obtain ⟨r, _, _, ran⟩ := j
  obtain ⟨ctx, e, hctx, he, run⟩ := runPredicate_ok known ran
  obtain ⟨τ, res⟩ := program_res he run
  simp only [predicateContext, bind_ok, require_ok, pure_ok, Except.ok.injEq] at hctx
  obtain ⟨raw, hraw, d, hd, r', hr', _, plan, _, bounded, made⟩ := hctx
  obtain ⟨dec, ok⟩ := typedDatum_conforms hd
  simp only [checkContext, List.all_cons, Bool.and_eq_true] at bounded
  have now := bounded.1.1.1.2.2.2.2.2.2.2.2.2.1
  have inputs := bounded.1.1.1.2.2.2.2.2.2.2.2.2.2.1
  have outputs := bounded.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨ctx, raw, τ, ?_, hraw, by rw [← made]; exact dec, by rw [← made]; exact ok, fun o ho => ?_, fun p hp => ?_, res⟩
  · subst made
    exact ⟨rfl, rfl, rfl, by simpa [conforms, conformsAt] using now, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, plan⟩
  · exact shown_small (d := 27) ((conforms_each (d := 32) inputs).2 _ (List.mem_map.mpr ⟨o, ho, rfl⟩)) (by simp) (by shows)
  · exact shown_small (d := 27) ((conforms_each (d := 32) outputs).2 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)) (by simp) (by shows)

/-- Where a guard judged, it ran on what the kernel shows, and accepted. -/
theorem judged_runs {g : Program} (here : Keeps g ref s) (genuine : Spares g ref a) {place : PredicateTarget} (j : Judged c s tx a place ref) :
    ∃ ctx raw τ, Sees (seen c s tx a) place ref ctx ∧ targetDatum (seen c s tx a) place = .ok raw ∧ decodeLedgerCbor raw = .ok ctx.targetDatumVal ∧
      conforms g.datumTy ctx.targetDatumVal = true ∧
      Res ctx g.redeemerTy [g.redeemerTy, g.datumTy] [ctx.redeemerVal, ctx.targetDatumVal] g.body τ (.done .accept) := by
  cases known : (knownTo s tx.body a.authorized.published).program ref with
  | none => obtain ⟨r, _, _, ran⟩ := j; simp [runPredicate, known] at ran
  | some p =>
    obtain rfl := known_guard here genuine known
    obtain ⟨ctx, raw, τ, sees, hraw, dec, ok, _, _, res⟩ := ran_sees known j
    exact ⟨ctx, raw, τ, sees, hraw, dec, ok, res⟩

theorem judged_sees (here : Installed ref s) (genuine : Genuine ref a) {place : PredicateTarget} (j : Judged c s tx a place ref) :
    ∃ ctx raw τ, Sees (seen c s tx a) place ref ctx ∧ targetDatum (seen c s tx a) place = .ok raw ∧ decodeLedgerCbor raw = .ok ctx.targetDatumVal ∧
      conforms bridgeDatumTy ctx.targetDatumVal = true ∧
      Res ctx unitTy [unitTy, bridgeDatumTy] [ctx.redeemerVal, ctx.targetDatumVal] (VaultProgram.body 2) τ (.done .accept) := judged_runs here genuine j

/-! ## What a transition loads -/

theorem refs_live (h : transition c s tx = .accepted a) : ∀ o ∈ a.authorized.loaded.refs, o ∈ s.objects := by
  have := (accepted_stages h).readOk
  simp only [readStage, bind_ok, require_ok] at this
  obtain ⟨_, _, refs, hrefs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := this
  simp only [Except.ok.injEq] at h
  rw [← h]
  refine steps_invariant (fun r : References => ∀ o ∈ r.objects, o ∈ s.objects) (fun r x t _ k e => ?_) (by simp) hrefs
  unfold readReference at e
  split at e
  · cases e; exact k
  · simp only [bind_ok, require_ok, Except.ok.injEq] at e
    obtain ⟨_, _, o, live, rfl⟩ := e
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact k x hx
    · cases List.mem_singleton.mp hx; exact (live_mem live).1
  · split at e
    · simp at e
    · simp only [bind_ok, require_ok, Except.ok.injEq] at e
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := e
      exact k

/-- One live object an id. -/
theorem one_live {s : LedgerState} (good : Good s) {o o' : VersionedObject} (h : o ∈ s.objects) (h' : o' ∈ s.objects) (same : o.ref.objectId = o'.ref.objectId) :
    o = o' := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h'
  have := (List.Nodup.getElem?_inj (by simpa using (List.getElem?_eq_some_iff.mp hi).1) good.ids).mp
    (show (s.objects.map (·.ref.objectId))[i]? = (s.objects.map (·.ref.objectId))[j]? by simp [hi, hj, same])
  subst this
  exact Option.some.inj (hi.symm.trans hj)

theorem inputs_live (h : transition c s tx = .accepted a) {i : Nat} {o : VersionedObject} (hi : a.authorized.loaded.inputs[i]? = some o) :
    o ∈ s.objects ∧ tx.body.consumedInputs[i]? = some o.ref := by
  have reads := (read_ok (accepted_stages h).readOk).inputs
  have len := collect_length reads
  have lt := (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨y, hy, e⟩ := collect_get reads (List.getElem?_eq_getElem (len ▸ lt))
  rw [hi] at hy
  cases hy
  obtain ⟨mem, is, _⟩ := input_mem e
  exact ⟨mem, by rw [is]; exact List.getElem?_eq_getElem _⟩

theorem outputs_paired (h : transition c s tx = .accepted a) :
    a.authorized.loaded.outputs = a.prepared.outputs ∧ a.authorized.loaded.outputs.length = tx.body.proposedOutputs.length := by
  have st := accepted_stages h
  have made := (syntax_ok st.syntaxOk).2.2.1
  have out := (read_ok st.readOk).outputs
  exact ⟨out, by rw [out]; simpa using congrArg List.length (materialize_ok made).2.1⟩

theorem withdrawn_small (h : transition c s tx = .accepted a) (k : AccountKey) : withdrawnFrom tx.body.withdrawals k < 2 ^ 256 := by
  have := (settleAccounts_ok (settle_ok (accepted_stages h).settleOk).2 k).1
  have : balanceOf s.accounts k < 2 ^ 256 := by unfold balanceOf; cases look s.accounts k <;> simp
  omega

/-- The first accounts a transition touches are those it draws on, in order. -/
theorem touched_withdrawal (h : transition c s tx = .accepted a) {i : Nat} {w : Withdrawal} (hw : tx.body.withdrawals[i]? = some w) :
    (touchedAccounts tx.body)[i]? = some w.account := by
  have nodup := withdrawals_nodup (syntax_ok (accepted_stages h).syntaxOk).2.2.2.2.1
  have same : ∀ {xs : List AccountKey}, xs.Nodup → xs.eraseDups = xs := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro nd
      obtain ⟨new, nd⟩ := List.nodup_cons.mp nd
      rw [List.eraseDups_cons, List.filter_eq_self.mpr (fun y hy => by simpa using fun e : y = x => new (e ▸ hy)), ih nd]
  rw [touchedAccounts, List.eraseDups_append, same nodup, List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp hw).1),
    List.getElem?_map, hw]
  rfl

theorem touched_all {w : Withdrawal} (hw : w ∈ tx.body.withdrawals) : w.account ∈ touchedAccounts tx.body := by
  rw [touchedAccounts, List.mem_eraseDups]
  exact List.mem_append_left _ (List.mem_map_of_mem hw)

/-! ## Payouts -/

/-- `o`, an object under the guard, is a vault with the terms `v`. -/
def Terms (o : VersionedObject) (v : Vault) : Prop := ∃ y, decodeLedgerCbor o.datum = .ok (variantVal "Vault" y) ∧ v.Is y

theorem terms_once {o : VersionedObject} {v w : Vault} (h : Terms o v) (h' : Terms o w) : v = w := by
  obtain ⟨_, e, is⟩ := h
  obtain ⟨_, e', is'⟩ := h'
  rw [e] at e'
  obtain ⟨_, rfl⟩ := variantVal_inj (Except.ok.inj e')
  exact Vault.once is is'

/-- **What stands behind a payout.** In an accepted transition, a withdrawal from the account of an object
    under the guard is of a vault's asset, and is all that leaves any account; nothing is minted or
    burned. It is `Backed`: while the vault is open, by an exit of exactly that amount, which a state of
    the other ledger shows that the vault believes; once closing has run out, by the final state; and
    never in between. The outputs pay whom the exit or deposit names. More than two thirds of the
    committee an import names signed the state it is from. -/
theorem vault_pays (here : Installed ref s) (genuine : Genuine ref a) (h : transition c s tx = .accepted a) {i : Nat} {w : Withdrawal} (hw : tx.body.withdrawals[i]? = some w)
    {o : VersionedObject} (owns : owningObject a.authorized.loaded w.principalId = some o) (guard : o.ownership.program = some ref) :
    ∃ v, Terms o v ∧ w.resourceId = v.asset ∧ tx.body.resourceDeltas = [] ∧ tx.body.withdrawals = [w] ∧
      Backed (seen c s tx a) (.withdrawal i) ref o.ref.objectId v w.amount.val ∧
      ∀ u ∈ a.authorized.imports, Attested c.verify c.commits u.carried := by
  have judged : Judged c s tx a (.withdrawal i) ref := required_judged h (by
    simp only [requiredPredicates, otherPredicates, List.mem_append, List.mem_filterMap]
    exact .inr (.inr (.inr (.inl ⟨(w, i), List.mk_mem_zipIdx_iff_getElem?.mpr hw, by simp [owns, guard]⟩))))
  obtain ⟨ctx, raw, τ, sees, hraw, dec, ok, res⟩ := judged_sees here genuine judged
  obtain ⟨k, o', v, y, hk, ho, e, is, alone, backed⟩ := accepts_withdrawal ok res sees (outputs_paired h).2 (withdrawn_small h)
  have hk' := touched_withdrawal h hw
  obtain rfl : k = w.account := Option.some.inj (hk.symm.trans hk')
  obtain rfl : o' = o := Option.some.inj (ho.symm.trans owns)
  have shapes := (syntax_ok (accepted_stages h).syntaxOk).2.2.2.2.1
  have nodup := withdrawals_nodup shapes
  have taken : withdrawnFrom tx.body.withdrawals w.account = w.amount.val := withdrawnFrom_one nodup (List.mem_of_getElem? hw)
  refine ⟨v, ⟨y, ?_, is⟩, alone.1, alone.2.1, ?_, taken ▸ backed, fun u hu => ((imports_attested h).2.2 u hu).2.1⟩
  · have : raw = o'.datum := by
      simp only [targetDatum, checkedView, hw, Option.bind_some, owns, Except.ok.injEq] at hraw
      exact hraw.symm
    rw [← this, dec, e]
  · have all : ∀ x ∈ tx.body.withdrawals, x = w := fun x hx => by
      have amount := withdrawnFrom_one nodup hx
      have positive : 0 < x.amount.val := by
        simp only [checkAccountShapes, bind_ok, require_ok] at shapes
        obtain ⟨_, ⟨some_, _⟩, _⟩ := shapes
        exact some_ x hx
      have same : x.account = w.account := by
        rcases alone.2.2 x.account (touched_all hx) with none_ | same
        · have : withdrawnFrom tx.body.withdrawals x.account % 2 ^ 256 = 0 := none_
          rw [amount, Nat.mod_eq_of_lt x.amount.isLt] at this
          omega
        · exact same
      obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp hx
      have hn : (tx.body.withdrawals.map (·.account))[m]? = (tx.body.withdrawals.map (·.account))[i]? := by
        simp [hm, hw, same]
      have := (List.Nodup.getElem?_inj (by simpa using (List.getElem?_eq_some_iff.mp hm).1) nodup).mp hn
      subst this
      exact Option.some.inj (hm.symm.trans hw)
    have mem := List.mem_of_getElem? hw
    clear alone backed taken sees res hraw hk hk' judged hw
    generalize tx.body.withdrawals = ws at *
    match ws, nodup, all, mem with
    | [x], _, all, _ => rw [all x (by simp)]
    | x :: y :: _, nodup, all, _ =>
      have e : x = y := (all x (by simp)).trans (all y (by simp)).symm
      simp [e] at nodup

/-! ## How vaults and peers change -/

/-- Consuming what a program guards ran it on that object's datum. -/
theorem consumed_runs {g : Program} (here : Keeps g ref s) (genuine : Spares g ref a) (h : transition c s tx = .accepted a) {i : Nat} {o : VersionedObject}
    (ho : a.authorized.loaded.inputs[i]? = some o) (guard : GuardedBy ref o.ownership) :
    ∃ ctx τ, Sees (seen c s tx a) (.input i) ref ctx ∧ decodeLedgerCbor o.datum = .ok ctx.targetDatumVal ∧ conforms g.datumTy ctx.targetDatumVal = true ∧
      Res ctx g.redeemerTy [g.redeemerTy, g.datumTy] [ctx.redeemerVal, ctx.targetDatumVal] g.body τ (.done .accept) := by
  obtain ⟨k, own⟩ := guard
  have judged : Judged c s tx a (.input i) ref := required_judged h (by
    simp only [requiredPredicates, List.mem_append, List.mem_filterMap]
    exact .inl ⟨(o, i), List.mk_mem_zipIdx_iff_getElem?.mpr ho, by simp [own, OwnershipGuard.program]⟩)
  obtain ⟨ctx, raw, τ, sees, hraw, dec, ok, res⟩ := judged_runs here genuine judged
  have : raw = o.datum := by
    simp only [targetDatum, checkedView, ho, Except.ok.injEq] at hraw
    exact hraw.symm
  exact ⟨ctx, τ, sees, this ▸ dec, ok, res⟩

/-- So did making it. -/
theorem created_runs {g : Program} (here : Keeps g ref s) (genuine : Spares g ref a) (h : transition c s tx = .accepted a) {j : Nat} {o : VersionedObject} {q : ProposedObject}
    (ho : (a.authorized.loaded.outputs.zip tx.body.proposedOutputs)[j]? = some (o, q)) (guard : GuardedBy ref o.ownership) :
    ∃ ctx τ, Sees (seen c s tx a) (.output j) ref ctx ∧ decodeLedgerCbor o.datum = .ok ctx.targetDatumVal ∧ conforms g.datumTy ctx.targetDatumVal = true ∧
      Res ctx g.redeemerTy [g.redeemerTy, g.datumTy] [ctx.redeemerVal, ctx.targetDatumVal] g.body τ (.done .accept) := by
  obtain ⟨k, own⟩ := guard
  obtain ⟨hout, hq⟩ := List.getElem?_zip_eq_some.mp ho
  have proposed : q.ownership = o.ownership := by
    have made := (materialize_ok (syntax_ok (accepted_stages h).syntaxOk).2.2.1).2.2.1
    rw [← (outputs_paired h).1] at made
    have := congrArg (·[j]?) made
    simp only [List.getElem?_map, hout, hq, Option.map_some, Option.some.injEq] at this
    exact this.symm
  have judged : Judged c s tx a (.output j) ref := required_judged h (by
    simp only [requiredPredicates, otherPredicates, List.mem_append, List.mem_filterMap]
    exact .inr (.inl ⟨(q, j), List.mk_mem_zipIdx_iff_getElem?.mpr hq, by simp [proposed, own, OwnershipGuard.onInit]⟩))
  obtain ⟨ctx, raw, τ, sees, hraw, dec, ok, res⟩ := judged_runs here genuine judged
  have : raw = o.datum := by
    simp only [targetDatum, checkedView, hout, Except.ok.injEq] at hraw
    exact hraw.symm
  exact ⟨ctx, τ, sees, this ▸ dec, ok, res⟩

theorem consumed_by (here : Installed ref s) (genuine : Genuine ref a) (h : transition c s tx = .accepted a) {i : Nat} {o : VersionedObject}
    (ho : a.authorized.loaded.inputs[i]? = some o) (guard : GuardedBy ref o.ownership) :
    ∃ d, decodeLedgerCbor o.datum = .ok d ∧ Consumed (seen c s tx a) i ref d := by
  obtain ⟨ctx, τ, sees, dec, ok, res⟩ := consumed_runs here genuine h ho guard
  exact ⟨_, dec, accepts_input ok res sees⟩

theorem created_by (here : Installed ref s) (genuine : Genuine ref a) (h : transition c s tx = .accepted a) {j : Nat} {o : VersionedObject} {q : ProposedObject}
    (ho : (a.authorized.loaded.outputs.zip tx.body.proposedOutputs)[j]? = some (o, q)) (guard : GuardedBy ref o.ownership) :
    ∃ d, decodeLedgerCbor o.datum = .ok d ∧ Created (seen c s tx a) ref o q d := by
  obtain ⟨ctx, τ, sees, dec, ok, res⟩ := created_runs here genuine h ho guard
  obtain ⟨o', q', at_, created⟩ := accepts_output ok res sees
  rw [show (seen c s tx a).loaded.outputs.zip (seen c s tx a).body.proposedOutputs = a.authorized.loaded.outputs.zip tx.body.proposedOutputs from rfl, ho] at at_
  cases at_
  exact ⟨_, dec, created⟩

/-- An output's reference: that of the input it is the next version of, or a new one. -/
theorem output_ref (h : transition c s tx = .accepted a) {j : Nat} {o : VersionedObject} {q : ProposedObject}
    (ho : (a.authorized.loaded.outputs.zip tx.body.proposedOutputs)[j]? = some (o, q)) :
    ((∀ i, q.identity ≠ .successor i) ∧ o.ref.version = 0) ∨
    ∃ i own, q.identity = .successor i ∧ a.authorized.loaded.inputs[i]? = some own ∧ o.ref = ⟨own.ref.objectId, own.ref.version + 1⟩ ∧
      ∀ p ∈ tx.body.proposedOutputs.take j, p.identity ≠ .successor i := by
  obtain ⟨hout, hq⟩ := List.getElem?_zip_eq_some.mp ho
  have refs := (materialize_ok (syntax_ok (accepted_stages h).syntaxOk).2.2.1).1
  rw [(outputs_paired h).1] at hout
  obtain ⟨r, hr, e⟩ := collect_get refs (show tx.body.proposedOutputs.zipIdx[j]? = some (q, j) by simp [hq])
  rw [List.getElem?_map, hout] at hr
  cases hr
  rcases outputRef_ok e with ⟨fresh, e⟩ | ⟨i, r, next, hr, e, first⟩
  · exact .inl ⟨fresh, by show ((o, q).1).ref.version = 0; rw [show (o, q).1.ref = _ from e]⟩
  · obtain ⟨own, hown, live⟩ := collect_get (read_ok (accepted_stages h).readOk).inputs hr
    exact .inr ⟨i, own, next, hown, Eq.trans e (by rw [(input_mem live).2.1]), first⟩

theorem kept_output (h : transition c s tx = .accepted a) {j : Nat} {o : VersionedObject} {q : ProposedObject}
    (ho : (a.authorized.loaded.outputs.zip tx.body.proposedOutputs)[j]? = some (o, q)) (object : q.isPayment = false) : o ∈ a.next.objects := by
  rw [(accepted_stages h).nextIs]
  refine List.mem_append_left _ (List.mem_map.mpr ⟨(o, q), List.mem_filter.mpr ⟨?_, by simp [object]⟩, rfl⟩)
  rw [← (outputs_paired h).1]
  exact List.mem_of_getElem? ho

/-- A live object after a transition was there before it, or is one of its outputs. -/
theorem next_object (h : transition c s tx = .accepted a) {o : VersionedObject} (ho : o ∈ a.next.objects) :
    o ∈ s.objects ∨ ∃ (j : Nat) (q : ProposedObject), (a.authorized.loaded.outputs.zip tx.body.proposedOutputs)[j]? = some (o, q) := by
  rw [(accepted_stages h).nextIs] at ho
  rcases List.mem_append.mp ho with new | old
  · obtain ⟨⟨o', q⟩, mem, rfl⟩ := List.mem_map.mp new
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (List.mem_filter.mp mem).1
    exact .inr ⟨j, q, by rw [(outputs_paired h).1]; exact hj⟩
  · exact .inl (List.mem_filter.mp old).1

/-- What `Becomes` says of an object in an accepted transition. -/
theorem becomes_next (h : transition c s tx = .accepted a) {i : Nat} {o : VersionedObject} (ho : a.authorized.loaded.inputs[i]? = some o)
    {P : VersionedObject → Val → Prop} (b : Becomes (seen c s tx a) i P) (guard : GuardedBy ref o.ownership) :
    ∃ (j : Nat) (o' : VersionedObject) (q : ProposedObject),
      (a.authorized.loaded.outputs.zip tx.body.proposedOutputs)[j]? = some (o', q) ∧ q.identity = .successor i ∧ o' ∈ a.next.objects ∧
      o'.ref = ⟨o.ref.objectId, o.ref.version + 1⟩ ∧ GuardedBy ref o'.ownership ∧ ∃ x, decodeLedgerCbor o'.datum = .ok x ∧ P o x := by
  obtain ⟨own, o', q, hown, mem, next, same, x, dec, p⟩ := b
  obtain rfl : own = o := Option.some.inj (hown.symm.trans ho)
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp mem
  refine ⟨j, o', q, hj, next, kept_output h hj (by simp [ProposedObject.isPayment, next]), ?_, ?_, x, dec, p⟩
  · rcases output_ref h hj with ⟨fresh, _⟩ | ⟨i', own', is, hown', e, _⟩
    · exact absurd next (fresh i)
    · rw [next] at is
      cases is
      rw [ho] at hown'
      cases hown'
      exact e
  · obtain ⟨k, g⟩ := guard
    exact ⟨k, same _ _ _ g⟩

/-- **Every way a vault changes.** An accepted transition that consumes a vault makes its next version, under
    the same guard, with terms that `VaultMoves` allows. So its asset, claim, limit and waiting time stay;
    the state shown while closing gives way only to a later one, or, in a handover, to itself; and whom
    it believes changes only by a handover (`handover_signed`). The states shown are certified, and none it takes over is from the future. -/
theorem vault_changes (here : Installed ref s) (genuine : Genuine ref a) (h : transition c s tx = .accepted a) {i : Nat} {o : VersionedObject} {v : Vault}
    (ho : a.authorized.loaded.inputs[i]? = some o) (is : IsVault ref o v) :
    ∃ o' w, o' ∈ a.next.objects ∧ o'.ref = ⟨o.ref.objectId, o.ref.version + 1⟩ ∧ IsVault ref o' w ∧
      VaultMoves (seen c s tx a) (.input i) ref o.ref.objectId v w ∧ ∀ u ∈ a.authorized.imports, Attested c.verify c.commits u.carried := by
  obtain ⟨guard, y, dec, isV⟩ := is
  obtain ⟨d, dec', consumed⟩ := consumed_by here genuine h ho guard
  rw [dec] at dec'
  cases Except.ok.inj dec'
  generalize hd : variantVal "Vault" y = d at consumed
  cases consumed with
  | vault v' is' becomes =>
    obtain ⟨_, rfl⟩ := variantVal_inj hd
    obtain rfl := Vault.once isV is'
    obtain ⟨_, o', _, _, _, live, e, guard', x, dec, z, w, rfl, isW, moves⟩ := becomes_next h ho becomes guard
    exact ⟨o', w, live, e, ⟨guard', z, dec, isW⟩, moves, fun u hu => ((imports_attested h).2.2 u hu).2.1⟩
  | _ => simp [variantVal] at hd

/-- **A peer changes only by the next handover**, by the committee it believed, for it. -/
theorem peer_changes (here : Installed ref s) (genuine : Genuine ref a) (h : transition c s tx = .accepted a) {i : Nat} {o : VersionedObject} {p : Peer}
    (ho : a.authorized.loaded.inputs[i]? = some o) (is : IsPeer ref o p) :
    ∃ o' q H, o' ∈ a.next.objects ∧ o'.ref = ⟨o.ref.objectId, o.ref.version + 1⟩ ∧ IsPeer ref o' q ∧
      HandsOver a.statements c.effectiveTimeMs o.ref.objectId p.trust p.era H ∧ HandedOver p H q := by
  obtain ⟨guard, y, dec, isP⟩ := is
  obtain ⟨d, dec', consumed⟩ := consumed_by here genuine h ho guard
  rw [dec] at dec'
  cases Except.ok.inj dec'
  generalize hd : variantVal "Peer" y = d at consumed
  cases consumed with
  | peer p' is' becomes =>
    obtain ⟨_, rfl⟩ := variantVal_inj hd
    obtain rfl := Peer.once isP is'
    obtain ⟨_, o', _, _, _, live, e, guard', x, dec, z, q, H, rfl, isQ, says, handed⟩ := becomes_next h ho becomes guard
    exact ⟨o', q, H, live, e, ⟨guard', z, dec, isQ⟩, says, handed⟩
  | _ => simp [variantVal] at hd

/-- **Who stands behind a handover**: of the committee that `trust` is the hash of, members of more than two
    thirds of the weight, each with a signature over a statement for this ledger that says it, by a key
    whose hash is the member's id. So nobody with less than that can hand over, whatever else they are. The
    last state it names is not from the future. -/
theorem handover_signed (h : transition c s tx = .accepted a) {contract trust : Digest32} {era : Nat} {H : Handover}
    (by_ : HandsOver a.statements c.effectiveTimeMs contract trust era H) : committeeHash H.members = .ok trust ∧ H.last.throughMs ≤ c.effectiveTimeMs ∧
      ∃ signers : List (PrincipalId × Nat), signers.Sublist H.members ∧ (H.members.map (·.2)).sum * 2 < (signers.map (·.2)).sum * 3 ∧
        ∀ m ∈ signers, ∃ x ∈ a.statements, statementDigest x.2 = .ok x.1 ∧ x.2.logId = tx.body.logId ∧ x.2.domainId = tx.body.domainId ∧
          x.2.typeId = handoverType ∧ (∃ y, decodeLedgerCbor x.2.payload = .ok y ∧ H.Is y) ∧ ∃ sig, Signed c x.1 m.1 sig := by
  obtain ⟨_, _, past, named, signers, some_, most, each_⟩ := by_
  refine ⟨named, past, signers, some_, most, fun m hm => ?_⟩
  obtain ⟨x, hx, kind, who, says⟩ := each_ m hm
  obtain ⟨digest, log, domain, signed⟩ := statements_signed h x hx
  exact ⟨x, hx, digest, log, domain, kind, says, signed _ who⟩

/-- **Exits stay as they were announced**: no transition consumes one. -/
theorem announced_stays (here : Installed ref s) (genuine : Genuine ref a) (good : Good s) (h : transition c s tx = .accepted a) {o : VersionedObject} (live : o ∈ s.objects)
    {m : Exit} (is : IsExit ref o m) : o ∈ a.next.objects := by
  rw [(accepted_stages h).nextIs]
  refine List.mem_append_right _ (List.mem_filter.mpr ⟨live, ?_⟩)
  simp only [decide_eq_true_eq]
  intro consumed
  obtain ⟨r, hr, same⟩ := List.mem_map.mp consumed
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
  obtain ⟨o', ho', read⟩ := collect_get (read_ok (accepted_stages h).readOk).inputs hi
  obtain ⟨live', rfl, _⟩ := input_mem read
  obtain rfl := one_live good live' live same
  obtain ⟨guard, y, dec, _⟩ := is
  obtain ⟨d, dec', consumed⟩ := consumed_by here genuine h ho' guard
  rw [dec] at dec'
  cases Except.ok.inj dec'
  generalize hd : variantVal _ y = d at consumed
  cases consumed <;> simp [variantVal] at hd

/-! ## No allowances -/

/-- **The guard grants nothing and revokes nothing** in the name of what it guards. -/
theorem vault_grants_nothing (here : Installed ref s) (genuine : Genuine ref a) (i : Nat) :
    ¬ Judged c s tx a (.grant i) ref ∧ ¬ Judged c s tx a (.revocation i) ref := by
  constructor <;> intro judged <;> obtain ⟨_, _, _, sees, _, _, _, res⟩ := judged_sees here genuine judged
  · exact refuses_grant res sees
  · exact refuses_revocation res sees

/-! ## Messages -/

/-- **A deposit is announced for what was paid in, once, within the limit.** Making a deposit message means:
    the vault it names is live and open, its account gives nothing out and takes in exactly the amount, and
    holds no more than the limit then. Nothing paid here settles what a guarded object owes, such as a post
    that was struck, so no such payment passes for a deposit. The message holds nothing, and nothing else under the guard is made,
    so the same payment is not announced again. -/
theorem deposit_backed (here : Installed ref s) (genuine : Genuine ref a) (good : Good s) (h : transition c s tx = .accepted a) {j : Nat} {o : VersionedObject}
    {q : ProposedObject} {m : Deposit} (ho : (a.authorized.loaded.outputs.zip tx.body.proposedOutputs)[j]? = some (o, q)) (is : IsDeposit ref o m) :
    ∃ vault ∈ s.objects, ∃ v, IsVault ref vault v ∧ vault.ref.objectId = m.vault ∧ v.closing = none ∧ 0 < m.amount ∧
      paidTo tx.body (objectPrincipal m.vault, v.asset) = m.amount ∧
      balanceOf a.next.accounts (objectPrincipal m.vault, v.asset) = balanceOf s.accounts (objectPrincipal m.vault, v.asset) + m.amount ∧
      balanceOf a.next.accounts (objectPrincipal m.vault, v.asset) ≤ v.limit ∧ (∀ q ∈ tx.body.proposedOutputs, q.allocatedTo = none) ∧
      Alone.Message (seen c s tx a) ref o q := by
  obtain ⟨guard, y, dec, isD⟩ := is
  obtain ⟨d, dec', created⟩ := created_by here genuine h ho guard
  rw [dec] at dec'
  cases Except.ok.inj dec'
  generalize hd : variantVal "Deposit" y = d at created
  cases created with
  | deposit m' is' alone some_ takenIn =>
    obtain ⟨_, rfl⟩ := variantVal_inj hd
    obtain rfl : m = m' := Deposit.once isD is'
    obtain ⟨free, ⟨o1, l1, v1, vault1, id1, isOpen⟩, o2, l2, v2, k, vault2, id2, ⟨_, k1, k2⟩, none_, paid, within⟩ := takenIn
    obtain rfl := one_live good (refs_live h _ l1) (refs_live h _ l2) (id1.trans id2.symm)
    obtain rfl : v1 = v2 := by
      obtain ⟨_, _, x, y⟩ := says_once vault1 vault2
      exact Vault.once x y
    obtain rfl : k = (objectPrincipal m.vault, v1.asset) := Prod.ext k1 k2
    have small := withdrawn_small h (objectPrincipal m.vault, v1.asset)
    have none_ : withdrawnFrom tx.body.withdrawals (objectPrincipal m.vault, v1.asset) = 0 := by
      rw [← Nat.mod_eq_of_lt small]; exact none_
    have moved := (accounts_exact h (objectPrincipal m.vault, v1.asset)).1
    have bound : ∀ (t : Accounts) k, balanceOf t k < 2 ^ 256 := fun t k => by unfold balanceOf; cases look t k <;> simp
    have b1 := bound a.next.accounts (objectPrincipal m.vault, v1.asset)
    have b2 := bound s.accounts (objectPrincipal m.vault, v1.asset)
    have paid : paidTo tx.body (objectPrincipal m.vault, v1.asset) = m.amount := by
      rw [← Nat.mod_eq_of_lt (show paidTo tx.body (objectPrincipal m.vault, v1.asset) < 2 ^ 256 by omega)]; exact paid
    have within : balanceOf s.accounts (objectPrincipal m.vault, v1.asset) % 2 ^ 256 + m.amount ≤ v1.limit := within
    rw [Nat.mod_eq_of_lt b2] at within
    refine ⟨o1, refs_live h _ l1, v1, vault1, id1, isOpen, some_, paid, by omega, by omega, fun q hq => ?_, alone⟩
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hq
    have lt := (List.getElem?_eq_some_iff.mp hn).1
    have pairs := (outputs_paired h).2
    obtain ⟨o', ho'⟩ : ∃ o', a.authorized.loaded.outputs[n]? = some o' := ⟨a.authorized.loaded.outputs[n]'(by omega), List.getElem?_eq_getElem _⟩
    exact free (o', q) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨ho', hn⟩))
  | _ => simp [variantVal] at hd

/-- **An exit is announced once, for no more than what was burned** of the claim it names. -/
theorem exit_burned (here : Installed ref s) (genuine : Genuine ref a) (h : transition c s tx = .accepted a) {j : Nat} {o : VersionedObject}
    {q : ProposedObject} {m : Exit} (ho : (a.authorized.loaded.outputs.zip tx.body.proposedOutputs)[j]? = some (o, q)) (is : IsExit ref o m) :
    0 < m.amount ∧ m.amount ≤ quantityOf m.claim (burnsOf tx.body.resourceDeltas) ∧ Alone.Message (seen c s tx a) ref o q := by
  obtain ⟨guard, y, dec, isE⟩ := is
  obtain ⟨d, dec', created⟩ := created_by here genuine h ho guard
  rw [dec] at dec'
  cases Except.ok.inj dec'
  generalize hd : variantVal "Exit" y = d at created
  cases created with
  | exit m' is' alone some_ burned =>
    obtain ⟨_, rfl⟩ := variantVal_inj hd
    obtain rfl : m = m' := Exit.once isE is'
    exact ⟨some_, burned, alone⟩
  | _ => simp [variantVal] at hd

/-! ## Where vaults and peers come from -/

/-- The object an output continues, if it is the next version of one: that object, as an input. -/
theorem continued (h : transition c s tx = .accepted a) {j : Nat} {o : VersionedObject} {q : ProposedObject} {tag : String}
    (ho : (a.authorized.loaded.outputs.zip tx.body.proposedOutputs)[j]? = some (o, q)) (from_ : Continues (seen c s tx a) ref q tag) :
    ∃ (i : Nat) (own : VersionedObject), a.authorized.loaded.inputs[i]? = some own ∧ own ∈ s.objects ∧ o.ref.objectId = own.ref.objectId ∧
      Says ref own.ownership own.datum tag fun _ => True := by
  obtain ⟨i, own, next, hown, says⟩ := from_
  refine ⟨i, own, hown, (inputs_live h hown).1, ?_, says⟩
  rcases output_ref h ho with ⟨fresh, _⟩ | ⟨i', own', is, hown', e, _⟩
  · exact absurd next (fresh i)
  · rw [next] at is
    cases is
    cases Option.some.inj (hown.symm.trans hown')
    rw [e]

/-- One step back from a live peer: it was there, or is the next version of a peer after a handover. -/
theorem peer_before (here : Installed ref s) (genuine : Genuine ref a) (h : transition c s tx = .accepted a) (good : Good a.next) {o : VersionedObject} {q : Peer}
    (live : o ∈ a.next.objects) (is : IsPeer ref o q) :
    o ∈ s.objects ∨ ∃ own ∈ s.objects, ∃ p, IsPeer ref own p ∧ own.ref.objectId = o.ref.objectId ∧
      ∃ H, HandsOver a.statements c.effectiveTimeMs own.ref.objectId p.trust p.era H ∧ HandedOver p H q := by
  rcases next_object h live with old | ⟨j, qo, ho⟩
  · exact .inl old
  refine .inr ?_
  obtain ⟨guard, y, dec, isP⟩ := id is
  obtain ⟨d, dec', created⟩ := created_by here genuine h ho guard
  rw [dec] at dec'
  cases Except.ok.inj dec'
  generalize hd : variantVal "Peer" y = d at created
  cases created with
  | peer from_ =>
    obtain ⟨i, own, hown, before, same, guard', z, decz, _⟩ := continued h ho from_
    obtain ⟨d, dec', consumed⟩ := consumed_by here genuine h hown guard'
    rw [decz] at dec'
    cases Except.ok.inj dec'
    generalize hz : variantVal "Peer" z = d at consumed
    cases consumed with
    | peer p isP' _ =>
      obtain ⟨_, rfl⟩ := variantVal_inj hz
      have isOwn : IsPeer ref own p := ⟨guard', z, decz, isP'⟩
      obtain ⟨o', q', H, live', e, is', says, handed⟩ := peer_changes here genuine h hown isOwn
      obtain rfl := one_live good live live' (by rw [same, e])
      obtain rfl : q = q' := by
        obtain ⟨_, _, x, y⟩ := says_once is is'
        exact Peer.once x y
      exact ⟨own, before, p, isOwn, same.symm, H, says, handed⟩
    | _ => simp [variantVal] at hz
  | _ => simp [variantVal] at hd

/-- One step back from a live vault: it was there, or is the next version of one, or was opened now. -/
theorem vault_before (here : Installed ref s) (genuine : Genuine ref a) (h : transition c s tx = .accepted a) (good : Good a.next) {o : VersionedObject} {w : Vault}
    (live : o ∈ a.next.objects) (is : IsVault ref o w) :
    o ∈ s.objects ∨ (∃ own ∈ s.objects, ∃ v, IsVault ref own v ∧ own.ref.objectId = o.ref.objectId ∧ ∃ i, VaultMoves (seen c s tx a) (.input i) ref own.ref.objectId v w) ∨
      (o.ref.version = 0 ∧ o ∈ a.authorized.loaded.outputs ∧ w.closing = none ∧ w.away.base = none) := by
  rcases next_object h live with old | ⟨j, qo, ho⟩
  · exact .inl old
  refine .inr ?_
  obtain ⟨guard, y, dec, isV⟩ := id is
  obtain ⟨d, dec', created⟩ := created_by here genuine h ho guard
  rw [dec] at dec'
  cases Except.ok.inj dec'
  generalize hd : variantVal "Vault" y = d at created
  cases created with
  | vault w' isW holds from_ =>
    obtain ⟨_, rfl⟩ := variantVal_inj hd
    obtain rfl := Vault.once isV isW
    rcases from_ with ⟨fresh, isOpen, unnoted⟩ | from_
    · refine .inr ⟨?_, List.mem_of_getElem? (List.getElem?_zip_eq_some.mp ho).1, isOpen, unnoted⟩
      rcases output_ref h ho with ⟨_, zero⟩ | ⟨i, _, next, _⟩
      · exact zero
      · exact absurd next (fresh i)
    · obtain ⟨i, own, hown, before, same, guard', z, decz, _⟩ := continued h ho from_
      obtain ⟨d, dec', consumed⟩ := consumed_by here genuine h hown guard'
      rw [decz] at dec'
      cases Except.ok.inj dec'
      generalize hz : variantVal "Vault" z = d at consumed
      cases consumed with
      | vault v isV' _ =>
        obtain ⟨_, rfl⟩ := variantVal_inj hz
        have isOwn : IsVault ref own v := ⟨guard', z, decz, isV'⟩
        obtain ⟨o', w', live', e, is', moves, _⟩ := vault_changes here genuine h hown isOwn
        obtain rfl := one_live good live live' (by rw [same, e])
        obtain rfl : w = w' := by
          obtain ⟨_, _, x, y⟩ := says_once is is'
          exact Vault.once x y
        exact .inl ⟨own, before, v, isOwn, same.symm, i, moves⟩
      | _ => simp [variantVal] at hz
  | _ => simp [variantVal] at hd

/-- **When closing has run out, nothing changes the vault.** No transition from then on consumes it, so
    its final state stays, and it never opens. -/
theorem closed_stays (here : Installed ref s) (genuine : Genuine ref a) (good : Good s) (h : transition c s tx = .accepted a) {o : VersionedObject} {v : Vault} {k : Closing}
    (live : o ∈ s.objects) (is : IsVault ref o v) (closing : v.closing = some k) (late : v.ends k ≤ c.effectiveTimeMs) : o ∈ a.next.objects := by
  rw [(accepted_stages h).nextIs]
  refine List.mem_append_right _ (List.mem_filter.mpr ⟨live, ?_⟩)
  simp only [decide_eq_true_eq]
  intro consumed
  obtain ⟨r, hr, same⟩ := List.mem_map.mp consumed
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
  obtain ⟨o', ho', read⟩ := collect_get (read_ok (accepted_stages h).readOk).inputs hi
  obtain ⟨live', rfl, _⟩ := input_mem read
  obtain rfl := one_live good live' live same
  obtain ⟨_, _, _, _, _, moves, _⟩ := vault_changes here genuine h ho' is
  have late : v.ends k ≤ (seen c s tx a).effectiveTimeMs := late
  cases moves with
  | close _ isOpen => rw [closing] at isOpen; cases isOpen
  | shown was _ _ isClosing early =>
    cases Option.some.inj (closing.symm.trans isClosing)
    omega
  | handover _ _ _ _ _ how =>
    rcases how with ⟨isOpen, _⟩ | ⟨was, isClosing, early, _⟩
    · rw [closing] at isOpen; cases isOpen
    · cases Option.some.inj (closing.symm.trans isClosing)
      omega

end accepted

/-! ## Over a history -/

/-- A genesis whose program under `ref` is the guard starts a ledger where it is installed. -/
theorem genesis_installed {g : Genesis} {s : LedgerState} {ref : Digest32} (h : genesisState g = .ok s)
    (genuine : ∀ p ∈ g.programs, p.ref = .ok ref → p = vaultGuard) : Installed ref s := by
  simp only [genesisState, bind_ok] at h
  obtain ⟨s1, h1, s2, h2, s3, h3, h4⟩ := h
  have k1 := steps_invariant (Installed ref) (fun s p t mem k e => by
    simp only [startProgram, bind_ok, recode_ok, Except.ok.injEq] at e
    obtain ⟨r, named, rfl⟩ := e
    intro q hq
    rcases lookup_put hq with ⟨rfl, rfl⟩ | old
    · exact genuine _ mem named
    · exact k q old) (by intro p hp; simp at hp) h1
  have entry : ∀ {m s e t}, startEntry m s e = .ok t → t.programs = s.programs := fun e => by
    simp only [startEntry, bind_ok, require_ok, Except.ok.injEq] at e
    obtain ⟨_, _, _, _, _, _, rfl⟩ := e
    rfl
  have k2 := steps_invariant (fun s => s.programs = s1.programs) (fun s d t _ k e => by
    simp only [startResource, bind_ok, require_ok, Except.ok.injEq] at e
    obtain ⟨_, _, _, _, _, _, rfl⟩ := e
    exact k) rfl h2
  have k3 := steps_invariant (fun s => s.programs = s1.programs) (fun s w t _ k e => by
    simp only [startAccount, bind_ok, require_ok, Except.ok.injEq] at e
    obtain ⟨_, _, _, _, _, made, rfl⟩ := e
    exact (entry made).trans k) k2 h3
  have k4 := steps_invariant (fun s => s.programs = s1.programs) (fun s o t _ k e => by
    simp only [startObject, bind_ok, require_ok, Except.ok.injEq] at e
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, z, made, rfl⟩ := e
    exact (steps_invariant (fun s => s.programs = s1.programs) (fun _ _ _ _ k e => (entry e).trans k) k made :)) k3 h4
  intro p hp
  rw [k4] at hp
  exact k1 p hp

/-- A step pays out of the vault `vault`, on the strength of the import `u`. -/
def PaysBy (x : Step) (vault : Digest32) (u : ImportUse) : Prop :=
  ∃ (i : Nat) (w : Withdrawal) (o : VersionedObject), x.tx.body.withdrawals[i]? = some w ∧ owningObject x.did.authorized.loaded w.principalId = some o ∧
    o.ref.objectId = vault ∧ u ∈ x.did.authorized.imports ∧ u.target = .withdrawal i

theorem PaysBy.actor {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (h : transition c s tx = .accepted a)
    {vault : Digest32} {u : ImportUse} (p : PaysBy ⟨c, tx, a⟩ vault u) : u.actor = objectPrincipal vault := by
  obtain ⟨i, w, o, hw, owns, rfl, hu, target⟩ := p
  have actor := (import_judged h hu).1
  have found := List.find?_some owns
  simp only [Bool.and_eq_true, decide_eq_true_eq] at found
  rw [target] at actor
  have hw : tx.body.withdrawals[i]? = some w := hw
  have owns : owningObject a.authorized.loaded w.principalId = some o := owns
  simp only [importActor, hw, Option.bind_some, owns, Option.map_some, Option.some.injEq] at actor
  rw [← actor, found.2]

theorem run_accepted {s t : LedgerState} {txs : List Step} (run : Run s txs t) : ∀ x ∈ txs, ∃ m, transition x.context m x.tx = .accepted x.did := by
  induction run with
  | nil => simp
  | step accepted _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, accepted⟩
    · exact ih x hx

/-- **Nothing is paid for twice.** Over any run, two payouts of one vault never rest on the same row of
    another ledger (the same exit; the same account or object in one state), whoever signed the states it
    was shown in; nor on the same deposit message, which is consumed. -/
theorem paid_once {s t : LedgerState} {txs : List Step} (run : Run s txs t) : txs.Pairwise fun x y =>
    (∀ vault u u', PaysBy x vault u → PaysBy y vault u' → u.carried.key ≠ u'.carried.key) ∧
    ∀ r ∈ x.tx.body.consumedInputs, r ∉ y.tx.body.consumedInputs := by
  have did := run_accepted run
  have rows := (import_used_once run).1
  have inputs := (consumed_once run).1
  clear run
  induction txs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [importedIn, List.flatMap_cons, List.map_append] at rows
    simp only [List.flatMap_cons] at inputs
    obtain ⟨_, restRows, apart⟩ := List.nodup_append.mp rows
    obtain ⟨_, restInputs, apart'⟩ := List.nodup_append.mp inputs
    refine .cons (fun y hy => ⟨fun vault u u' p p' same => ?_, fun r hr hr' => ?_⟩)
      (ih (fun y hy => did y (List.mem_cons_of_mem _ hy)) restRows restInputs)
    · obtain ⟨_, hx⟩ := did x List.mem_cons_self
      obtain ⟨_, hy'⟩ := did y (List.mem_cons_of_mem _ hy)
      have e := p.actor hx
      have e' := p'.actor hy'
      obtain ⟨_, _, _, _, _, _, hu, _⟩ := p
      obtain ⟨_, _, _, _, _, _, hu', _⟩ := p'
      exact apart _ (List.mem_map_of_mem hu) _ (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨y, hy, hu'⟩)) (by rw [e, e', same])
    · exact apart' r hr r (List.mem_flatMap.mpr ⟨y, hy, hr'⟩) rfl

/-- **No more leaves than came in.** Over any run, what an account paid out and what it still holds is
    what it held and took in. -/
theorem vault_covers {s t : LedgerState} {txs : List Step} (run : Run s txs t) (k : AccountKey) :
    (txs.map fun x => withdrawnFrom x.tx.body.withdrawals k).sum + balanceOf t.accounts k =
      balanceOf s.accounts k + (txs.map fun x => paidTo x.tx.body k).sum := by
  induction run with
  | nil => simp
  | step accepted _ _ ih =>
    have := (accounts_exact accepted k).1
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The committees that `contract`, which believed as `p` says, was handed to, until `q`: in each step, the
    committee believed until then says who follows (`HandsOver`, `handover_signed`). -/
inductive Handed (contract : Digest32) : Peer → List (Step × Handover) → Peer → Prop
  | nil (p : Peer) : Handed contract p [] p
  | cons {x : Step} {h : Handover} {p q r : Peer} {hs : List (Step × Handover)} (says : HandsOver x.did.statements x.context.effectiveTimeMs contract p.trust p.era h)
      (handed : HandedOver p h q) (more : Handed contract q hs r) : Handed contract p ((x, h) :: hs) r

/-- **`era` counts the handovers**: it grows by exactly one with each, and never falls. The ledger believed
    stays the same one. -/
theorem era_grows {contract : Digest32} {p q : Peer} {hs : List (Step × Handover)} (h : Handed contract p hs q) :
    q.era = p.era + hs.length ∧ q.log = p.log ∧ q.domain = p.domain := by
  induction h with
  | nil => simp
  | cons _ handed _ ih =>
    obtain ⟨_, rfl⟩ := handed
    obtain ⟨era, log, domain⟩ := ih
    exact ⟨by simp only [era, List.length_cons]; omega, log, domain⟩

/-- **A handover counts once, and in its turn**: each names the contract, and the number of those before it. -/
theorem handed_in_turn {contract : Digest32} {p q : Peer} {hs : List (Step × Handover)} (h : Handed contract p hs q) :
    hs.map (·.2.era) = List.range' p.era hs.length ∧ ∀ x ∈ hs, x.2.contract = contract := by
  induction h with
  | nil => simp
  | cons says handed _ ih =>
    obtain ⟨_, rfl⟩ := handed
    refine ⟨by simp [List.range'_succ, says.now, ih.1], fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact says.here
    · exact ih.2 x hx

/-- What of a vault's terms never changes, and whom it believes after the handovers `hs`. -/
structure Descends (vault : Digest32) (v : Vault) (hs : List (Step × Handover)) (w : Vault) : Prop where
  asset : w.asset = v.asset
  claim : w.claim = v.claim
  limit : w.limit = v.limit
  waitMs : w.waitMs = v.waitMs
  away : Handed vault v.away hs w.away

theorem Descends.refl {vault : Digest32} (v : Vault) : Descends vault v [] v := ⟨rfl, rfl, rfl, rfl, .nil _⟩

/-- A change of a vault is at most one handover. -/
theorem moves_descend {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}
    {place : PredicateTarget} {ref vault : Digest32} {v m w : Vault} {hs : List (Step × Handover)} (moves : VaultMoves (seen c s tx a) place ref vault v m)
    (more : Descends vault m hs w) : ∃ now, (∀ x ∈ now, x.1 = ⟨c, tx, a⟩) ∧ Descends vault v (now ++ hs) w := by
  obtain ⟨h1, h2, h3, h4, away⟩ := more
  cases moves with
  | close | shown => exact ⟨[], by simp, h1, h2, h3, h4, away⟩
  | handover h q after says handed => exact ⟨[(⟨c, tx, a⟩, h)], by simp, h1, h2, h3, h4, .cons says handed away⟩

/-- **A peer comes only from a peer.** Over any run, every live peer was one at the start, under the same
    id, and believes now whom the handovers said to it in the run led to. So a ledger's peers are those
    its genesis made. -/
theorem peers_descend {ref : Digest32} {s t : LedgerState} {txs : List Step} (run : Run s txs t) (here : Installed ref s) (genuine : ∀ x ∈ txs, Genuine ref x.did) (good : Good s)
    {o : VersionedObject} {q : Peer} (live : o ∈ t.objects) (is : IsPeer ref o q) :
    ∃ own ∈ s.objects, ∃ p hs, IsPeer ref own p ∧ own.ref.objectId = o.ref.objectId ∧ Handed o.ref.objectId p hs q ∧ ∀ x ∈ hs, x.1 ∈ txs := by
  induction run with
  | nil => exact ⟨o, live, q, [], is, rfl, .nil _, by simp⟩
  | step accepted hash _ ih =>
    have good' := good_next good accepted hash
    obtain ⟨m, liveM, p, hs, isM, same, handed, did⟩ := ih (installed_next here (genuine _ List.mem_cons_self) accepted)
      (fun x hx => genuine x (List.mem_cons_of_mem _ hx)) good' live
    rcases peer_before here (genuine _ List.mem_cons_self) accepted good' liveM isM with old | ⟨own, before, p', isOwn, same', H, says, one⟩
    · exact ⟨m, old, p, hs, isM, same, handed, fun x hx => List.mem_cons_of_mem _ (did x hx)⟩
    · refine ⟨own, before, p', (⟨_, _, _⟩, H) :: hs, isOwn, same'.trans same, .cons ((same'.trans same) ▸ says) one handed, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (did x hx)

/-- **A vault comes from a vault, or was opened.** Over any run, every live vault either was one at the
    start, or was made in the run: new, open, and with no state noted. Since then its asset, claim, limit
    and waiting time are the same, and it believes whom the handovers said to it in the run led to. -/
theorem vaults_descend {ref : Digest32} {s t : LedgerState} {txs : List Step} (run : Run s txs t) (here : Installed ref s) (genuine : ∀ x ∈ txs, Genuine ref x.did) (good : Good s)
    {o : VersionedObject} {w : Vault} (live : o ∈ t.objects) (is : IsVault ref o w) :
    ∃ own v hs, IsVault ref own v ∧ own.ref.objectId = o.ref.objectId ∧ Descends o.ref.objectId v hs w ∧ (∀ x ∈ hs, x.1 ∈ txs) ∧
      (own ∈ s.objects ∨ (own.ref.version = 0 ∧ (∃ x ∈ txs, own ∈ x.did.authorized.loaded.outputs) ∧ v.closing = none ∧ v.away.base = none)) := by
  induction run with
  | nil => exact ⟨o, w, [], is, rfl, .refl w, by simp, .inl live⟩
  | step accepted hash _ ih =>
    have good' := good_next good accepted hash
    obtain ⟨m, v, hs, isM, same, descends, did, origin⟩ := ih (installed_next here (genuine _ List.mem_cons_self) accepted)
      (fun x hx => genuine x (List.mem_cons_of_mem _ hx)) good' live
    rcases origin with liveM | ⟨zero, ⟨x, hx, made⟩, isOpen, unnoted⟩
    · rcases vault_before here (genuine _ List.mem_cons_self) accepted good' liveM isM with old | ⟨own, before, v', isOwn, same', i, moves⟩ | ⟨zero, made, isOpen, unnoted⟩
      · exact ⟨m, v, hs, isM, same, descends, fun x hx => List.mem_cons_of_mem _ (did x hx), .inl old⟩
      · obtain ⟨now, didNow, all⟩ := moves_descend ((same'.trans same) ▸ moves) descends
        refine ⟨own, v', now ++ hs, isOwn, same'.trans same, all, fun x hx => ?_, .inl before⟩
        rcases List.mem_append.mp hx with hx | hx
        · rw [didNow x hx]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (did x hx)
      · exact ⟨m, v, hs, isM, same, descends, fun x hx => List.mem_cons_of_mem _ (did x hx), .inr ⟨zero, ⟨_, List.mem_cons_self, made⟩, isOpen, unnoted⟩⟩
    · exact ⟨m, v, hs, isM, same, descends, fun x hx => List.mem_cons_of_mem _ (did x hx), .inr ⟨zero, ⟨x, List.mem_cons_of_mem _ hx, made⟩, isOpen, unnoted⟩⟩

/-- **The final state stays.** Once closing has run out, no later transition changes the vault: the very
    same object is live ever after. `late` says that the times of later transitions are not before the
    end, as they are where a log's times never go back. -/
theorem final_state_stays {ref : Digest32} {s t : LedgerState} {txs : List Step} (run : Run s txs t) (here : Installed ref s) (genuine : ∀ x ∈ txs, Genuine ref x.did) (good : Good s)
    {o : VersionedObject} {v : Vault} {k : Closing} (live : o ∈ s.objects) (is : IsVault ref o v) (closing : v.closing = some k)
    (late : ∀ x ∈ txs, v.ends k ≤ x.context.effectiveTimeMs) : o ∈ t.objects := by
  induction run with
  | nil => exact live
  | step accepted hash _ ih =>
    exact ih (installed_next here (genuine _ List.mem_cons_self) accepted) (fun x hx => genuine x (List.mem_cons_of_mem _ hx))
        (good_next good accepted hash) (closed_stays here (genuine _ List.mem_cons_self) good accepted live is closing (late _ List.mem_cons_self))
      fun x hx => late x (List.mem_cons_of_mem _ hx)

/-- **After closing, the final state decides.** Once closing has run out, every payout of the vault that
    an import backs rests on that one state of the other ledger. It pays an exit there, a claim someone
    held there who signed for it, or gives back a deposit not taken up there. -/
theorem final_pays {ref : Digest32} {s t : LedgerState} {txs : List Step} (run : Run s txs t) (here : Installed ref s) (genuine : ∀ x ∈ txs, Genuine ref x.did) (good : Good s)
    {o : VersionedObject} {v : Vault} {k : Closing} (live : o ∈ s.objects) (is : IsVault ref o v) (closing : v.closing = some k)
    (late : ∀ x ∈ txs, v.ends k ≤ x.context.effectiveTimeMs) {x : Step} (hx : x ∈ txs) {u : ImportUse} (pays : PaysBy x o.ref.objectId u) :
    k.state = some (Noted.of u) ∧ OfLedger v.away u ∧ ∃ m w, x.tx.body.withdrawals = [w] ∧ w.resourceId = v.asset ∧
      (PaysExit (seen x.context m x.tx x.did) ref o.ref.objectId v w.amount.val u ∨ PaysClaim (seen x.context m x.tx x.did) v w.amount.val u ∨
        ∃ i, Returns (seen x.context m x.tx x.did) (.withdrawal i) ref o.ref.objectId v w.amount.val k.state) := by
  induction run with
  | nil => cases hx
  | @step c s _ tx a rest accepted hash _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨i, w, o', hw, owns, same, hu, target⟩ := pays
      have loaded : o' ∈ s.objects := by
        rcases List.mem_append.mp (List.mem_of_find?_eq_some owns) with h | h
        · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp h
          exact (inputs_live accepted hn).1
        · exact refs_live accepted _ h
      obtain rfl := one_live good loaded live same
      obtain ⟨⟨d, own⟩, y, dec, isV⟩ := id is
      obtain ⟨v', terms, asset, _, only, backed, _⟩ := vault_pays here (genuine _ List.mem_cons_self) accepted hw owns (by rw [own]; rfl)
      obtain rfl := terms_once terms ⟨y, dec, isV⟩
      simp only [Backed, closing] at backed
      have one : ∀ {u'}, ActsOn (seen c s tx a) (.withdrawal i) u' → u = u' := fun acts => by
        have : a.authorized.imports = _ := acts.1
        rw [show (Step.mk c tx a).did.authorized.imports = a.authorized.imports from rfl, this] at hu
        exact List.mem_singleton.mp hu
      rcases backed.2 with ⟨_, u', state, acts, of, how⟩ | back
      · obtain rfl := one acts
        exact ⟨state, of, s, w, only, asset, how.elim .inl fun h => .inr (.inl h)⟩
      · obtain ⟨b, m, _, _, _, _, _, final⟩ := id back
        cases hs : k.state with
        | none =>
          rw [hs] at final
          have : a.authorized.imports = [] := final
          rw [show (Step.mk c tx a).did.authorized.imports = a.authorized.imports from rfl, this] at hu
          cases hu
        | some n =>
          rw [hs] at final
          obtain ⟨u', _, acts, of, e, _⟩ := final
          obtain rfl := one acts
          exact ⟨by rw [e], of, s, w, only, asset, .inr (.inr ⟨i, hs ▸ back⟩)⟩
    · exact ih (installed_next here (genuine _ List.mem_cons_self) accepted) (fun x hx => genuine x (List.mem_cons_of_mem _ hx))
        (good_next good accepted hash) (closed_stays here (genuine _ List.mem_cons_self) good accepted live is closing (late _ List.mem_cons_self))
        (fun x hx => late x (List.mem_cons_of_mem _ hx)) hx

/-- **Each holder is paid once after closing.** Of all payouts once closing has run out, no two pay out the
    same account of the other ledger. With `final_pays`: it gets exactly what the final state says it
    holds, once. The two imports name the other ledger's domain by its hash; `named` says that no other
    name has that hash. -/
theorem claim_paid_once {ref : Digest32} {s t : LedgerState} {txs : List Step} (run : Run s txs t) (here : Installed ref s) (genuine : ∀ x ∈ txs, Genuine ref x.did) (good : Good s)
    {o : VersionedObject} {v : Vault} {k : Closing} (live : o ∈ s.objects) (is : IsVault ref o v) (closing : v.closing = some k)
    (late : ∀ x ∈ txs, v.ends k ≤ x.context.effectiveTimeMs)
    (named : ∀ u ∈ importedIn txs, ∀ u' ∈ importedIn txs, hashText u.carried.attestation.domainId = hashText u'.carried.attestation.domainId →
      u.carried.attestation.domainId = u'.carried.attestation.domainId) :
    txs.Pairwise fun x y => ∀ u u' j n j' n', PaysBy x o.ref.objectId u → PaysBy y o.ref.objectId u' →
      u.carried.row = .account j n → u'.carried.row = .account j' n' → j ≠ j' := by
  refine (paid_once run).imp_of_mem fun {x y} hx hy apart u u' j n j' n' p p' row row' same => apart.1 _ u u' p p' ?_
  obtain ⟨state, ⟨log, domain⟩, _⟩ := final_pays run here genuine good live is closing late hx p
  obtain ⟨state', ⟨log', domain'⟩, _⟩ := final_pays run here genuine good live is closing late hy p'
  have through := congrArg Noted.throughMs (Option.some.inj (state.symm.trans state'))
  have used : ∀ {x u}, x ∈ txs → PaysBy x o.ref.objectId u → u ∈ importedIn txs := fun hx p => by
    obtain ⟨_, _, _, _, _, _, hu, _⟩ := p
    exact List.mem_flatMap.mpr ⟨_, hx, hu⟩
  have name := named u (used hx p) u' (used hy p') (domain.trans domain'.symm)
  simp only [LedgerImport.key, row, row', ImportedRow.name, log, log', name, same]
  rw [show u.carried.attestation.executedThroughMs = u'.carried.attestation.executedThroughMs from through]

/-- What ties the principal of `vault`'s accounts to the vault, in one step. The principal is the hash of
    the vault's id: no other object read or consumed has it, and the key this step's context has for it, if
    any, does not hash to it. And if an object with that id is made here, it is made as a vault. -/
structure Apart (ref vault : Digest32) (x : Step) : Prop where
  named : ∀ o ∈ x.did.authorized.loaded.inputs ++ x.did.authorized.loaded.refs, objectPrincipal o.ref.objectId = objectPrincipal vault →
    o.ref.objectId = vault
  unkeyed : ∀ key, x.context.keys.lookup (objectPrincipal vault) = some key → principalId key ≠ objectPrincipal vault
  made : ∀ o ∈ x.did.authorized.loaded.outputs, o.ref.objectId = vault → o.ref.version = 0 → ∃ v, IsVault ref o v

theorem Apart.unsigned {ref vault : Digest32} {x : Step} (apart : Apart ref vault x) {message : Digest32} {sig : ByteArray} : ¬ Signed x.context message (objectPrincipal vault) sig := fun ⟨key, at_, same, _⟩ =>
  apart.unkeyed key at_ same

/-- Whatever has the id is a vault, and there is no allowance over its accounts. -/
structure Unlent (ref vault : Digest32) (s : LedgerState) : Prop where
  isVault : ∀ o ∈ s.objects, o.ref.objectId = vault → ∃ v, IsVault ref o v
  none : ∀ o ∈ s.objects, ∀ cap, o.capability = some cap → cap.spec.grantor ≠ some (objectPrincipal vault)

section unlent
variable {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} {ref vault : Digest32}

theorem loaded_live (h : transition c s tx = .accepted a) {o : VersionedObject}
    (ho : o ∈ a.authorized.loaded.inputs ++ a.authorized.loaded.refs) : o ∈ s.objects := by
  rcases List.mem_append.mp ho with ho | ho
  · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp ho
    exact (inputs_live h hn).1
  · exact refs_live h _ ho

/-- An object that answers for the vault's accounts is the vault, under the guard. -/
theorem judges_vault (h : transition c s tx = .accepted a) (unlent : Unlent ref vault s) (apart : Apart ref vault ⟨c, tx, a⟩) {target : PredicateTarget}
    (judges : ObjectJudges c s tx a target (objectPrincipal vault)) : Judged c s tx a target ref := by
  obtain ⟨o, mem, same, ref', guard, judged⟩ := judges
  obtain ⟨v, ⟨_, own⟩, _⟩ := unlent.isVault o (loaded_live h mem) (apart.named o mem same)
  rw [own] at guard
  cases Option.some.inj guard
  exact judged

/-- That stays so with every transition. -/
theorem unlent_next (here : Installed ref s) (genuine : Genuine ref a) (good : Good s) (rooted : Rooted s) (h : transition c s tx = .accepted a)
    (hash : NoFreshCollision tx.body a.prepared.id) (unlent : Unlent ref vault s) (apart : Apart ref vault ⟨c, tx, a⟩) : Unlent ref vault a.next := by
  have good' := good_next good h hash
  constructor
  · intro o live is
    rcases next_object h live with old | ⟨j, q, ho⟩
    · exact unlent.isVault o old is
    rcases output_ref h ho with ⟨_, zero⟩ | ⟨i, own, _, hown, e, _⟩
    · exact apart.made o (List.mem_of_getElem? (List.getElem?_zip_eq_some.mp ho).1) is zero
    · obtain ⟨v, isV⟩ := unlent.isVault own (inputs_live h hown).1 (by rw [← is, e])
      obtain ⟨o', w, live', e', isW, _⟩ := vault_changes here genuine h hown isV
      obtain rfl := one_live good' live live' (by rw [e, e'])
      exact ⟨w, isW⟩
  · intro o live cap hc grantor
    have st := accepted_stages h
    rcases next_object h live with old | ⟨j, q, ho⟩
    · exact unlent.none o old cap hc grantor
    obtain ⟨hout, hq⟩ := List.getElem?_zip_eq_some.mp ho
    have same : q.capability = some cap := by
      have made := (syntax_ok st.syntaxOk).2.2.1
      simp only [materialize, bind_ok] at made
      obtain ⟨refs, named, made⟩ := made
      have lt : j < refs.length := by
        rw [collect_length named, List.length_zipIdx]
        exact (List.getElem?_eq_some_iff.mp hq).1
      obtain ⟨y, hy, one⟩ := collect_get made (x := (refs[j], q)) (List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem lt, hq⟩)
      rw [(outputs_paired h).1, hy] at hout
      cases hout
      simp only [materializeOne, bind_ok, Except.ok.injEq] at one
      obtain ⟨_, _, rfl⟩ := one
      exact hc
    cases is : q.identity with
    | account =>
      obtain ⟨_, _, _, _, e⟩ := output_judged rooted h (List.mem_of_getElem? hq)
      simp [checkCapabilityOutput, same, is] at e
    | successor i =>
      obtain ⟨x, hx, e⟩ := successor_unchanged rooted h (List.mem_of_getElem? hq) is same
      exact unlent.none x (inputs_live h hx).1 cap e grantor
    | fresh =>
      rcases delegation_narrows rooted h (List.mem_of_getElem? hq) is same with ⟨root, _⟩ | ⟨_, parent, _, d⟩
      · rcases grants_by_leave rooted h hq is same root grantor with ⟨sig, _, signed⟩ | judges
        · exact apart.unsigned signed
        · exact (vault_grants_nothing here genuine j).1 (judges_vault h unlent apart judges)
      · exact unlent.none parent.object (loaded_live h (List.mem_append.mpr d.among)) _ d.carries (d.narrower.grantor ▸ grantor)

end unlent

/-- **Nobody ever gets an allowance over a vault's accounts.** If there is none at the start of a run, as at
    a genesis that makes none or before the vault is opened, there is none after it. -/
theorem never_lent {s t : LedgerState} {txs : List Step} (run : Run s txs t) {ref vault : Digest32} (here : Installed ref s)
    (genuine : ∀ x ∈ txs, Genuine ref x.did) (good : Good s) (rooted : Rooted s) (unlent : Unlent ref vault s) (apart : ∀ x ∈ txs, Apart ref vault x) :
    Unlent ref vault t := by
  induction run with
  | nil => exact unlent
  | step accepted hash _ ih =>
    exact ih (installed_next here (genuine _ List.mem_cons_self) accepted) (fun x hx => genuine x (List.mem_cons_of_mem _ hx))
      (good_next good accepted hash) (rooted_next rooted accepted)
      (unlent_next here (genuine _ List.mem_cons_self) good rooted accepted hash unlent (apart _ List.mem_cons_self))
      fun x hx => apart x (List.mem_cons_of_mem _ hx)

/-- **Every withdrawal from a vault is one its guard backed.** Over a run that starts without an allowance
    over the vault's accounts, whatever leaves them does so as `vault_pays` says: there is no other way. -/
theorem only_backed {s t : LedgerState} {txs : List Step} (run : Run s txs t) {ref vault : Digest32} (here : Installed ref s)
    (genuine : ∀ x ∈ txs, Genuine ref x.did) (good : Good s) (rooted : Rooted s) (unlent : Unlent ref vault s) (apart : ∀ x ∈ txs, Apart ref vault x)
    {x : Step} (hx : x ∈ txs) {i : Nat} {w : Withdrawal} (hw : x.tx.body.withdrawals[i]? = some w) (from_ : w.principalId = objectPrincipal vault) :
    ∃ before, transition x.context before x.tx = .accepted x.did ∧ ∃ o ∈ before.objects, ∃ v, IsVault ref o v ∧ o.ref.objectId = vault ∧
      w.resourceId = v.asset ∧ x.tx.body.withdrawals = [w] ∧ x.tx.body.resourceDeltas = [] ∧
      Backed (seen x.context before x.tx x.did) (.withdrawal i) ref vault v w.amount.val ∧
      ∀ u ∈ x.did.authorized.imports, Attested x.context.verify x.context.commits u.carried := by
  induction run with
  | nil => cases hx
  | @step c s _ tx a rest accepted hash _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · have apart := apart _ List.mem_cons_self
      have genuine := genuine _ List.mem_cons_self
      obtain ⟨live, _, ways⟩ := withdrawals_authorize accepted
      rcases ways i w hw with signs | accepts | ⟨_, _, _, h, _, _, found, spec, _⟩
      · obtain ⟨_, _, signed⟩ := signers_signed accepted _ signs
        exact (apart.unsigned (from_ ▸ signed)).elim
      · obtain ⟨x, mem, own, ref', guard, _⟩ := accepts
        obtain ⟨o, owns⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨x, mem, by simp [guard, own]⟩ :
          (owningObject a.authorized.loaded w.principalId).isSome = true)
        have found := List.find?_some owns
        simp only [Bool.and_eq_true, decide_eq_true_eq] at found
        have loaded := List.mem_of_find?_eq_some owns
        have is := apart.named o loaded (found.2.trans from_)
        obtain ⟨v, isV⟩ := unlent.isVault o (loaded_live accepted loaded) is
        obtain ⟨⟨d, own⟩, y, dec, terms⟩ := id isV
        obtain ⟨v', terms', asset, deltas, only, backed, attested⟩ := vault_pays here genuine accepted hw owns (by rw [own]; rfl)
        obtain rfl := terms_once terms' ⟨y, dec, terms⟩
        exact ⟨s, accepted, o, loaded_live accepted loaded, _, isV, is, asset, only, deltas, is ▸ backed, attested⟩
      · obtain ⟨mem, carries, _⟩ := findHeld_ok found
        exact (unlent.none h.object (loaded_live accepted (List.mem_append.mpr mem)) h.cap carries (by rw [spec, ← from_]; rfl)).elim
    · exact ih (installed_next here (genuine _ List.mem_cons_self) accepted) (fun x hx => genuine x (List.mem_cons_of_mem _ hx))
        (good_next good accepted hash) (rooted_next rooted accepted)
        (unlent_next here (genuine _ List.mem_cons_self) good rooted accepted hash unlent (apart _ List.mem_cons_self))
        (fun x hx => apart x (List.mem_cons_of_mem _ hx)) hx

end ChronologLedger.Bridge
