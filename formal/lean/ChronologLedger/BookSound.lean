import ChronologLedger.Authorization
import ChronologLedger.SupplyHistory
import ChronologLedger.Window

/-!
# What holds of the money book, whatever the rules around it are (Spec 07 §8.2, Spec 03 §6)

A vault's home runs `strike` and nothing of the ledger's rules. Here is that this is enough to follow a ledger (`by_the_book`),
that any rules can only refuse (`rules_only_refuse`), and what nobody can do who makes new rules:

1. Conservation: `run_conservation`.
2. Whoever signed nothing and gave no contract a say keeps what they had: `untouched_balance` (and `Rows.untouched`).
3. Whoever signed loses at most what they were shown: `never_more_than_shown`.
4. What was signed takes effect at most once: `carried_out_once`, `once_until`.
5. What lies in a contract leaves its balance only by its program's own word: `untouched_balance`.
-/

namespace ChronologLedger

/-! ## Home follows, and rules can only refuse -/

private theorem book_mark (s : LedgerState) (x : Topic × Mark × Marked) : (s.mark x).book = s.book.mark x := by
  obtain ⟨t, m, b⟩ := x
  simp only [LedgerState.mark]
  split <;> rfl

private theorem book_marks : ∀ (xs : List (Topic × Mark × Marked)) (s : LedgerState), (xs.foldl LedgerState.mark s).book = xs.foldl LedgerState.mark s.book
  | [], _ => rfl
  | x :: xs, s => by rw [List.foldl_cons, List.foldl_cons, book_marks xs, book_mark]

/-- An accepted transition as the book did it. -/
def Accepted.booked (a : Accepted) (c : BatchContext) (tx : BookTx) : Accepted :=
  { a with
    next := a.next.book
    fuel := c.bookCount tx.deal
    prepared := { a.prepared with uses := bookTopicsOf tx.deal a.prepared.id }
    settled := { a.settled with frozen := [] } }

private theorem hearTake_book {l : Ledgered} {u1 u2 : Uses} {srcs : List RowSource} {rows : Rows.State} {ag : List (PrincipalId × Agrees)} {t : Contract} {i : Nat} {x : Gives × Nat} {g : Go}
    (h : hearTake ⟨l, u1, srcs, rows, ag⟩ t i x = .ok g)
    (hsup : ∀ r, u1.how (.supply r) = some .write → u2.how (.supply r) = some .write) :
    hearTake ⟨l, u2, srcs, rows, ag⟩ t i x = .ok g := by
  unfold hearTake at h ⊢
  cases hr : rows[x.1.row]? with
  | none => rw [hr] at h; cases h
  | some row =>
    rw [hr] at h
    simp only [bind_ok] at h ⊢
    obtain ⟨by_, hby, to_, hto, rest⟩ := h
    refine ⟨by_, hby, to_, ?_, rest⟩
    unfold heardTo at hto ⊢
    cases hg : x.1.to_ with
    | one id => rw [hg] at hto; exact hto
    | supply y =>
      rw [hg] at hto
      simp only [bind_ok, require_ok] at hto ⊢
      obtain ⟨_, ⟨hw, hm⟩, rest2⟩ := hto
      exact ⟨(), ⟨hsup y.resourceId hw, hm⟩, rest2⟩

private theorem collect_hearTake_book {l : Ledgered} {u1 u2 : Uses} {srcs : List RowSource} {rows : Rows.State} {ag : List (PrincipalId × Agrees)} {t : Contract} {i : Nat}
    (hsup : ∀ r, u1.how (.supply r) = some .write → u2.how (.supply r) = some .write) :
    ∀ {xs : List (Gives × Nat)} {gs : List Go}, collect (hearTake ⟨l, u1, srcs, rows, ag⟩ t i) xs = .ok gs →
      collect (hearTake ⟨l, u2, srcs, rows, ag⟩ t i) xs = .ok gs
  | [], _, h => h
  | x :: xs, _, h => by
    simp only [collect, bind_ok] at h ⊢
    obtain ⟨g, hg, gs, hgs, e⟩ := h
    exact ⟨g, hearTake_book hg hsup, gs, collect_hearTake_book hsup hgs, e⟩

private theorem hearContract_book {l : Ledgered} {u1 u2 : Uses} {srcs : List RowSource} {rows : Rows.State} {ag : List (PrincipalId × Agrees)}
    (hsup : ∀ r, u1.how (.supply r) = some .write → u2.how (.supply r) = some .write)
    (x : (Contract × Word) × Nat) (h : Heard) (ok : hearContract ⟨l, u1, srcs, rows, ag⟩ x = .ok h) :
    hearContract ⟨l, u2, srcs, rows, ag⟩ x = .ok h := by
  unfold hearContract at ok ⊢
  simp only [bind_ok] at ok ⊢
  obtain ⟨u, formed, gs, hgs, rest⟩ := ok
  exact ⟨u, formed, gs, collect_hearTake_book hsup hgs, rest⟩

private theorem collect_hearContract_book {l : Ledgered} {u1 u2 : Uses} {srcs : List RowSource} {rows : Rows.State} {ag : List (PrincipalId × Agrees)}
    (hsup : ∀ r, u1.how (.supply r) = some .write → u2.how (.supply r) = some .write) :
    ∀ {xs : List ((Contract × Word) × Nat)} {hs : List Heard},
      collect (hearContract ⟨l, u1, srcs, rows, ag⟩) xs = .ok hs →
      collect (hearContract ⟨l, u2, srcs, rows, ag⟩) xs = .ok hs
  | [], _, h => h
  | x :: xs, _, h => by
    simp only [collect, bind_ok] at h ⊢
    obtain ⟨y, hy, ys, hys, e⟩ := h
    exact ⟨y, hearContract_book hsup x y hy, ys, collect_hearContract_book hsup hys, e⟩

private theorem find_append_other {all : Uses} {x : Topic × How} {t : Topic} (ne : x.1 ≠ t) :
    (all ++ [x]).find? (·.1 = t) = all.find? (·.1 = t) := by
  rw [List.find?_append]
  have hx : [x].find? (·.1 = t) = none := by simp [ne]
  rw [hx, Option.or_none]

private theorem find_map_other {all : Uses} {x : Topic × How} {t : Topic} (ne : x.1 ≠ t) :
    (all.map fun y => if y.1 = x.1 then (y.1, y.2.with x.2) else y).find? (·.1 = t) = all.find? (·.1 = t) := by
  induction all with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, List.find?_cons]
    by_cases h1 : y.1 = x.1
    · simp only [h1, ↓reduceIte, ne, decide_false]
      exact ih
    · simp only [h1, ↓reduceIte]
      by_cases h2 : y.1 = t
      · simp [h2]
      · simp [h2, ih]

private theorem uses_use_other {all : Uses} {x : Topic × How} {t : Topic} (ne : x.1 ≠ t) :
    (Uses.use all x).how t = all.how t := by
  unfold Uses.use Uses.how
  split
  · rw [find_append_other ne]
  · rw [find_map_other ne]

private theorem foldl_use_other (t : Topic) : ∀ (xs : Uses) (acc : Uses), (∀ x ∈ xs, x.1 ≠ t) →
    (xs.foldl Uses.use acc).how t = acc.how t
  | [], acc, _ => rfl
  | x :: xs, acc, hall => by
    rw [List.foldl_cons, foldl_use_other t xs _ (fun y hy => hall y (List.mem_cons_of_mem _ hy))]
    exact uses_use_other (hall x List.mem_cons_self)

/-- `topicsOf d o id` agrees with `bookTopicsOf d id` on `.supply r`. -/
private theorem topicsOf_supply (d : Deal) (o : Own) (id : Digest32) (r : ResourceId) :
    (topicsOf d o id).how (.supply r) = (bookTopicsOf d id).how (.supply r) := by
  unfold topicsOf
  rw [List.foldl_append]
  have h1 : ∀ x ∈ (looksFrozen d o).map (frozenTopic ·, How.read) ++
      o.freezes.flatMap (fun f => [(frozenTopic f.key, How.write), (.asset f.of_.resourceId, How.read)]),
      x.1 ≠ Topic.supply r := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h; simp [frozenTopic]
    · obtain ⟨f, _, hf⟩ := List.mem_flatMap.mp h
      rcases List.mem_cons.mp hf with rfl | hf
      · simp [frozenTopic]
      · cases List.mem_singleton.mp hf; simp
  rw [foldl_use_other (.supply r) _ _ h1]
  have nodup : ∀ (xs : Uses) (acc : Uses), (acc.map Prod.fst).Nodup → ((xs.foldl Uses.use acc).map Prod.fst).Nodup := by
    intro xs
    induction xs with
    | nil => intro acc h; exact h
    | cons x xs ih =>
      intro acc h
      rw [List.foldl_cons]
      refine ih _ ?_
      unfold Uses.use
      split
      · rename_i hnone
        rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨h, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun a ha b hb e => ?_⟩
        cases List.mem_singleton.mp hb
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
        have hf := List.find?_eq_none.mp hnone y hy
        simp [e] at hf
      · have : (acc.map (fun y => if y.1 = x.1 then (y.1, y.2.with x.2) else y)).map Prod.fst = acc.map Prod.fst := by
          rw [List.map_map]
          refine List.map_congr_left fun y _ => ?_
          dsimp only [Function.comp_def]; split <;> rfl
        rw [this]; exact h
  have refold : ∀ (xs acc : Uses), (xs.map Prod.fst).Nodup → (∀ x ∈ xs, x.1 ∉ acc.map Prod.fst) →
      ∀ t, (xs.foldl Uses.use acc).how t = (acc.how t).or (xs.how t) := by
    intro xs
    induction xs with
    | nil => intro acc _ _ t; simp [Uses.how]
    | cons x xs ih =>
      intro acc hnd hdisj t
      rw [List.map_cons, List.nodup_cons] at hnd
      rw [List.foldl_cons]
      have hnone : acc.find? (·.1 = x.1) = none := List.find?_eq_none.mpr fun y hy e => by
        have eq : y.1 = x.1 := of_decide_eq_true e
        exact hdisj x List.mem_cons_self (eq ▸ List.mem_map_of_mem hy)
      have hstep : Uses.use acc x = acc ++ [x] := by simp [Uses.use, hnone]
      rw [hstep]
      have hdisj' : ∀ y ∈ xs, y.1 ∉ (acc ++ [x]).map Prod.fst := by
        intro y hy hm
        rw [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | he
        · exact hdisj y (List.mem_cons_of_mem _ hy) hm
        · exact hnd.1 (he ▸ List.mem_map_of_mem hy)
      rw [ih (acc ++ [x]) hnd.2 hdisj' t]
      unfold Uses.how
      simp only [List.find?_append, List.find?_cons]
      cases ha : acc.find? (·.1 = t) with
      | some a => simp
      | none =>
        by_cases e : x.1 = t <;> simp [e]
  have := refold (bookTopicsOf d id) [] (nodup _ [] List.nodup_nil) (by simp) (.supply r)
  simpa [Uses.how] using this

/-- The book lets through what `transition` accepted, without needing the rules' `frozen` table. -/
theorem strikes {c : BatchContext} {s : LedgerState} {e : Entry} {a : Accepted} (h : transition c s e = .accepted a) :
    strike c s.book (e.toBookTx a.prepared.ownDigest) = .ok (a.booked c (e.toBookTx a.prepared.ownDigest)) := by
  have hc := carried h
  have hf := syntax_ok (accepted_stages h).syntaxOk
  obtain ⟨o, auth, reads, ⟨answers, asked, heard⟩, once, defines, takes, dealt, kept, supplies, atMs, nextIs⟩ := hc
  let tx := e.toBookTx a.prepared.ownDigest
  have opens : bookOpens c s.book tx = .ok { a.prepared with uses := bookTopicsOf tx.deal a.prepared.id } := by
    simp only [bookOpens, bind_ok, require_ok, recode_ok, Except.ok.injEq]
    refine ⟨(), o.reads, _, o.named, _, o.planned, (), o.home, (), o.window.1, (), o.window.2, (), o.tried, (), o.fits, (), o.formed, (), o.shapes, (), o.asks, (), o.says, _, o.brings, (), o.first, ?_⟩
    cases hp : a.prepared
    simp [tx, Entry.toBookTx, hp]
  have readsOk : bookReads s.book tx.deal { a.prepared with uses := bookTopicsOf tx.deal a.prepared.id } = .ok a.loaded := by
    simp only [bookReads, readStage, bind_ok, each_ok, Except.ok.injEq]
    exact ⟨_, reads.contracts, (), reads.defined, _, reads.takes ▸ reads.rows, (), reads.takes ▸ reads.leave, by rw [← reads.takes]⟩
  have asksOk : bookAsks c s.book tx.deal { a.prepared with uses := bookTopicsOf tx.deal a.prepared.id } a.statements a.loaded = .ok a.heard := by
    simp only [bookAsks, askStage, bind_ok, each_ok, require_ok, Except.ok.injEq]
    refine ⟨answers, asked, a.heard, ?_, (), once, (), defines, rfl⟩
    rw [← heard_agrees heard]
    refine collect_hearContract_book (fun r hr => ?_) heard
    rw [hf.uses, BatchContext.uses, topicsOf_supply] at hr
    exact hr
  have dealsOk : bookDeals c s.book tx.deal a.loaded a.heard = .ok { a.settled with frozen := [] } := by
    simp only [bookDeals, bind_ok, Except.ok.injEq]
    exact ⟨_, takes ▸ dealt, (), takes ▸ kept, _, takes ▸ supplies, by rw [← takes, ← atMs]⟩
  simp only [strike, bind_ok, Except.ok.injEq]
  refine ⟨_, opens, _, auth, _, readsOk, _, asksOk, _, dealsOk, ?_⟩
  simp only [Accepted.booked, Accepted.mk.injEq, and_true]
  refine ⟨?_, trivial, rfl⟩
  rw [nextIs]
  have marks := book_marks (marksOf (e.toBookTx a.prepared.ownDigest).deal a.prepared.id a.settled) s
  simp only [commit, List.foldl_nil]
  rw [show marksOf (e.toBookTx a.prepared.ownDigest).deal a.prepared.id { a.settled with frozen := [] } =
      marksOf (e.toBookTx a.prepared.ownDigest).deal a.prepared.id a.settled from rfl, ← marks]
  rfl

/-- **Home follows a ledger without its rules**: from the book of the state before, `strike` comes to the book of the state after, with the same deal. -/
theorem by_the_book {c : BatchContext} {s : LedgerState} {e : Entry} {a : Accepted} (h : transition c s e = .accepted a) :
    ∃ b, strike c s.book (e.toBookTx a.prepared.ownDigest) = .ok b ∧ b.next = a.next.book ∧ b.settled.takes = a.settled.takes :=
  ⟨_, strikes h, rfl, rfl⟩

/-- **Rules can only refuse (Spec 03 §6):** whatever arbitrary rules `r` say (even hostile ones),
    the book's state after `runWithRules` is either unchanged (`bs`) or the exact state that `strike` alone came to. -/
theorem rules_only_refuse {α : Type} (r : ArbitraryRules α) (c : BatchContext) (rs : α) (bs : LedgerState) (e : Entry) :
    (runWithRules r c rs bs e).2 = bs ∨
    ∃ ownDigest a, ownHash e.own = .ok ownDigest ∧ strike c bs (e.toBookTx ownDigest) = .ok a ∧ (runWithRules r c rs bs e).2 = a.next := by
  unfold runWithRules
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · rename_i ownDigest ho
      split
      · exact .inl rfl
      · rename_i a hs
        dsimp only
        split
        · exact .inl rfl
        · exact .inr ⟨ownDigest, a, ho, hs, rfl⟩

/-! ## What no rules can do -/

/-- Somebody signed a step, or the entry that it stands in. -/
def Step.agreed (x : Step) (who : PrincipalId) : Prop :=
  agreedBy x.context x.tx.signatures (sigPayload x.tx.deal.logId x.tx.deal.domainId x.did.prepared.id) who
instance (x : Step) (who : PrincipalId) : Decidable (x.agreed who) := by unfold Step.agreed; infer_instance
/-- A thing was asked in a step, and answered. -/
def Step.asked (x : Step) (id : PrincipalId) : Prop := ∃ h ∈ x.did.heard, h.contract.id = id
instance (x : Step) (id : PrincipalId) : Decidable (x.asked id) := by unfold Step.asked; infer_instance

/-- **Whoever signed nothing keeps what they have**, and so does a contract that nobody asked: no rules and no committee can take it. -/
theorem untouched_balance {s t : LedgerState} {txs : List Step} (run : BookRun s txs t) (good : Good s) {k : AccountKey}
    (no : ∀ x ∈ txs, ¬x.agreed k.1 ∧ ¬x.asked k.1) : balanceOf s.accounts k ≤ balanceOf t.accounts k := by
  induction run with
  | nil => exact Nat.le_refl _
  | @step c s t tx a rest accepted apart _ ih =>
    refine Nat.le_trans (Nat.le_of_not_lt fun less => ?_) (ih (good_next good accepted apart) fun x hx => no x (List.mem_cons_of_mem _ hx))
    obtain ⟨noSign, noAsk⟩ := no _ List.mem_cons_self
    obtain ⟨_, _, _, _, leave⟩ := balance_falls_by_leave accepted good less
    rcases leave with ⟨agreed, _⟩ | ⟨x, hx, is, _⟩
    · refine noSign ?_
      unfold Agreed at agreed
      rw [← accepted.opened.home.1, ← accepted.opened.home.2] at agreed
      exact agreed
    · exact noAsk ⟨x, hx, is⟩

end ChronologLedger
