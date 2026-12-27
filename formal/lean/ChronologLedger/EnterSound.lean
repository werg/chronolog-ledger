import ChronologLedger.Window
import ChronologLedger.ForGood

/-!
# What an entry can cost, and what is left of a refused one

The laws of `Enter.lean`. Together with those of `History.lean`, which hold with anything paid between the transitions, they say all that fees change.
-/

namespace ChronologLedger

variable {c : BatchContext} {s : LedgerState} {tx : TransitionIntent}

theorem offered_ok {f : Fees} {p : PaysFee} (h : offered c = .ok (some (f, p))) :
    c.fees = some f ∧ c.pays = some p ∧ c.author = some p.by_ ∧ p.shows = c.right.isSome := by
  unfold offered at h
  split at h
  · simp only [bind_ok] at h; obtain ⟨_, _, h⟩ := h; cases h
  · split at h
    · cases h
    · rename_i hf _ _ hp
      simp only [bind_ok, require_ok, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, a, _, b, rfl, rfl⟩ := h
      exact ⟨hf, hp, a, b⟩
theorem offered_none (h : offered c = .ok none) : c.fees = none := by
  unfold offered at h
  split at h
  · assumption
  · split at h
    · cases h
    · simp only [bind_ok] at h; obtain ⟨_, _, _, _, h⟩ := h; cases h

theorem owe_ok {f : Fees} {p : PaysFee} {units : Nat} {o : Owed} (h : owe c f p s units = .ok o) :
    o.by_ = p.by_ ∧ o.to_ = f.to_ ∧ o.asset = f.asset ∧ o.due ≤ p.most.val ∧ o.due ≤ units * f.price.val ∧ o.due ≤ balanceOf s.accounts (o.by_, o.asset) := by
  simp only [owe, bind_ok, require_ok, Except.ok.injEq] at h
  obtain ⟨_, _, _, most, _, has, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, most, Nat.mul_le_mul_right _ (Nat.sub_le _ _), has⟩

/-- What an entry comes to, each way that it can go. -/
theorem enter_cases (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) :
    (∃ e, enter c s tx = ⟨.rejected e 1 (c.count tx.body), none, s⟩) ∨
    (c.fees = none ∧ enter c s tx = ⟨transition c s tx, none, (transition c s tx).state s⟩) ∨
    ∃ f p o, c.fees = some f ∧ c.pays = some p ∧ c.author = some p.by_ ∧ owe c f p s (c.count tx.body) = .ok o ∧
      enter c s tx = ⟨transition c (s.paid o) tx, some o, (transition c (s.paid o) tx).state (s.paid o)⟩ := by
  unfold enter
  simp only
  split
  · exact .inl ⟨_, rfl⟩
  · rename_i h; exact .inr (.inl ⟨offered_none h, rfl⟩)
  · rename_i f p h
    split
    · exact .inl ⟨_, rfl⟩
    · split
      · exact .inl ⟨_, rfl⟩
      · rename_i o ho
        have := offered_ok h
        exact .inr (.inr ⟨f, p, o, this.1, this.2.1, this.2.2.1, ho, rfl⟩)

/-- **Nobody pays more than they said, and nobody else pays**: what is taken is taken from whoever wrote the entry, to the account and in the asset that
    the ledger's config names, at no more than its price for the work, no more than the entry allows, and no more than there is. -/
theorem never_dearer {o : Owed} (h : (enter c s tx).owed = some o) :
    ∃ f p, c.fees = some f ∧ c.pays = some p ∧ c.author = some o.by_ ∧ o.to_ = f.to_ ∧ o.asset = f.asset ∧
      o.due ≤ p.most.val ∧ o.due ≤ c.count tx.body * f.price.val ∧ o.due ≤ balanceOf s.accounts (o.by_, o.asset) := by
  rcases enter_cases c s tx with ⟨e, is⟩ | ⟨_, is⟩ | ⟨f, p, o', hf, hp, ha, ho, is⟩
  · rw [is] at h; cases h
  · rw [is] at h; cases h
  · rw [is] at h; cases h
    obtain ⟨b, t, a, m, w, l⟩ := owe_ok ho
    exact ⟨f, p, hf, hp, b ▸ ha, t, a, m, w, l⟩

/-- **A refused entry leaves nothing but what it paid.** -/
theorem refused_leaves_payment (h : ∀ a, (enter c s tx).outcome ≠ .accepted a) :
    (enter c s tx).state = match (enter c s tx).owed with
      | none => s
      | some o => s.paid o := by
  rcases enter_cases c s tx with ⟨e, is⟩ | ⟨_, is⟩ | ⟨f, p, o, _, _, _, _, is⟩
  · rw [is]
  · rw [is] at h ⊢; exact refused_unchanged _ _ _ h
  · rw [is] at h ⊢; exact refused_unchanged _ _ _ h

/-- **Work beyond what is free is paid for by whoever makes it, also when it comes to nothing.** Where a ledger takes fees, an entry gets to its
    signatures and its programs only once it has paid. -/
theorem no_work_unpaid (fees : c.fees.isSome) (later : (enter c s tx).outcome.stage ≠ 1) : (enter c s tx).owed.isSome := by
  rcases enter_cases c s tx with ⟨e, is⟩ | ⟨no, _⟩ | ⟨f, p, o, _, _, _, _, is⟩
  · rw [is] at later; exact absurd rfl later
  · rw [no] at fees; cases fees
  · rw [is]; rfl

/-- What a member has for nothing is of their share: in each window no more than the config says (`Allowance.spend_window_cap`). -/
theorem free_is_shared {f : Fees} {p : PaysFee} {units : Nat} {o : Owed} (h : owe c f p s units = .ok o) (cheaper : o.due < units * f.price.val) :
    ∃ m row spent sh, o.share = some (m, row) ∧ f.share = some sh ∧ p.member f = some m ∧
      Allowance.spend (look s.shares m) c.effectiveTimeMs units sh.windowMs sh.units = some spent ∧ spent.row = some row ∧
      o.due = (units - spent.free) * f.price.val := by
  simp only [owe, bind_ok, require_ok, Except.ok.injEq] at h
  obtain ⟨⟨free, dev, shr⟩, got, _, _, _, _, rfl⟩ := h
  simp only at cheaper ⊢
  have some_ : free ≠ 0 := by rintro rfl; simp at cheaper
  unfold ofShare at got
  split at got
  · rename_i sh x hsh hx
    simp only [bind_ok] at got
    obtain ⟨⟨until_, d⟩, _, got⟩ := got
    simp only at got
    split at got
    · rename_i spent mine
      cases got
      split at mine
      · have row_ : ∃ row, spent.row = some row := by
          have := mine
          unfold Allowance.spend at this
          split at this
          · cases this
          · simp only [Option.some.injEq] at this
            subst this
            simp only at some_ ⊢
            rw [ite_eq_right some_]; exact ⟨_, rfl⟩
        obtain ⟨row, hr⟩ := row_
        refine ⟨memberId x.number, row, spent, sh, ?_, hsh, ?_, mine, hr, rfl⟩
        · simp [some_, hr]
        · simp [PaysFee.member, hsh, hx]
      · cases mine
    · cases got; exact absurd rfl some_
  · cases got; exact absurd rfl some_

/-- The step of a history that an entry is, if it was accepted. -/
def Entered.steps (e : Entered) (c : BatchContext) (tx : TransitionIntent) : List Step := match e.outcome with
  | .accepted a => [⟨c, tx, a⟩]
  | .rejected .. => []

/-- **An entry is a piece of a history**, whatever becomes of it: so all that holds over histories holds of what a ledger takes in, with fees. -/
theorem entered_run {t : LedgerState} {txs : List Step} {os : List Owed} (more : Run (enter c s tx).state txs os t)
    (apart : ∀ a, (enter c s tx).outcome = .accepted a → NoCollision (((enter c s tx).owed.map s.paid).getD s) tx a) :
    Run s ((enter c s tx).steps c tx ++ txs) ((enter c s tx).owed.toList ++ os) t := by
  rcases enter_cases c s tx with ⟨e, is⟩ | ⟨_, is⟩ | ⟨f, p, o, _, _, _, ho, is⟩
  · rw [is] at more ⊢; exact more
  · rw [is] at more apart ⊢
    cases h : transition c s tx with
    | accepted a => rw [h] at more apart; simp only [Entered.steps]; exact .step h (apart a rfl) more
    | rejected => rw [h] at more; simp only [Entered.steps]; exact more
  · rw [is] at more apart ⊢
    refine .paid o (owe_ok ho).2.2.2.2.2 ?_
    cases h : transition c (s.paid o) tx with
    | accepted a => rw [h] at more apart; simp only [Entered.steps]; exact .step h (apart a rfl) more
    | rejected => rw [h] at more; simp only [Entered.steps]; exact more

/-- What is wrong with what shows somebody to be a member is wrong in every state. -/
private theorem share_for_good {t : LedgerState} {now units : Nat} {f : Fees} {p : PaysFee} {e : String}
    (refused : ofShare c f p s units = .error e) : ∀ y, ofShare (c.at_ now) f p t units ≠ .ok y := by
  intro y h
  unfold ofShare at refused h
  split at refused
  · rename_i sh x hsh hx
    simp only [hsh, hx, bind_ok] at h
    obtain ⟨k, hk, _⟩ := h
    have : ∃ k, memberSince c s sh p x = .ok k := by
      unfold memberSince at hk ⊢
      simp only [BatchContext.at_] at hk
      split at hk
      · simp only at hk ⊢
        split at hk
        · exact ⟨_, rfl⟩
        · cases hk
      · exact ⟨_, rfl⟩
    obtain ⟨k, hk⟩ := this
    rw [hk] at refused
    simp only [bind, Except.bind] at refused
    split at refused <;> cases refused
  · cases refused
private theorem owe_for_good {t : LedgerState} {now units : Nat} {f : Fees} {p : PaysFee} {e : String}
    (refused : owe c f p s units = .error e) (stays : e ∉ changes) : ∀ o, owe (c.at_ now) f p t units ≠ .ok o := by
  intro o h
  simp only [owe, bind_ok] at h
  obtain ⟨y, hy, _⟩ := h
  cases hs : ofShare c f p s units with
  | error e' => exact share_for_good hs y hy
  | ok k =>
    simp only [owe, hs, bind, Except.bind, require] at refused
    split at refused
    · rename_i h1; split at h1
      · cases h1
      · cases h1; cases refused; exact stays (by decide)
    · split at refused
      · rename_i h1; split at h1
        · cases h1
        · cases h1; cases refused; exact stays (by decide)
      · cases refused

/-- **An entry that is refused for good stays refused**, in every state that the ledger comes to and at every later time. So nobody has to keep it. -/
theorem entered_for_good {t : LedgerState} {txs : List Step} {os : List Owed} {now : Nat} (goes : Later c s txs os t now)
    (refused : ∀ a, (enter c s tx).outcome ≠ .accepted a) (good : (enter c s tx).lasts = true) : ∀ a, (enter (c.at_ now) t tx).outcome ≠ .accepted a := by
  intro a h
  have offered_at : offered (c.at_ now) = offered c := rfl
  unfold enter at refused good h
  simp only [offered_at] at h
  cases ho : offered c with
  | error e => rw [ho] at h; cases h
  | ok x =>
    cases x with
    | none =>
      rw [ho] at refused good h
      simp only at refused good h
      cases ht : transition c s tx with
      | accepted b => exact refused b ht
      | rejected e n fuel =>
        simp only [Entered.lasts, ht, Option.isNone_none, Bool.true_and] at good
        exact refused_for_good goes ht good a h
    | some fp =>
      obtain ⟨f, p⟩ := fp
      rw [ho] at refused good h
      simp only at refused good h
      cases hs : syntaxStage c s tx with
      | error e =>
        simp only [hs, Entered.lasts, Option.isNone_none, Bool.true_and, lasts, decide_eq_true_eq] at good
        cases hl : syntaxStage (c.at_ now) t tx with
        | error e' => simp only [hl] at h; cases h
        | ok q => exact good.2 (syntax_passes goes hl _ hs)
      | ok q =>
        simp only [hs] at refused good h
        cases hw : owe c f p s (c.count tx.body) with
        | error e =>
          simp only [hw, Entered.lasts, Option.isNone_none, Bool.true_and, lasts, decide_eq_true_eq] at good
          cases hl : syntaxStage (c.at_ now) t tx with
          | error e' => simp only [hl] at h; cases h
          | ok q =>
            simp only [hl] at h
            cases hx : owe (c.at_ now) f p t ((c.at_ now).count tx.body) with
            | error e' => simp only [hx] at h; cases h
            | ok o => exact owe_for_good hw good.2 o hx
        | ok o =>
          simp only [hw] at refused good
          cases ht : transition c (s.paid o) tx with
          | accepted b => exact refused b ht
          | rejected e n fuel => simp [Entered.lasts, ht] at good

end ChronologLedger
