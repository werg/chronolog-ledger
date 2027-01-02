import ChronologLedger.History
import ChronologLedger.Genesis

/-!
# Who authorizes an accepted transition

Every signer agreed to it by a signature on the deal (`signers_signed`). Everything that is given was given up by
whoever it belonged to: they signed, or are a thing whose program, asked about this very transition, answered with that very give.
So a balance falls only by its owner's leave (`balance_falls_by_leave`), and nothing is made of an asset but as its descriptor
lets it be and by its issuer's leave (`made_by_leave`).
-/

namespace ChronologLedger

/-! ## Signatures -/

/-- A signature of the principal's, by the word of whoever has their key. -/
def Signed (c : BatchContext) (message : Digest32) (p : PrincipalId) (sig : ByteArray) : Prop := c.verify p message sig = true
/-- `p` agreed to the transition. -/
def Agreed (c : BatchContext) (s : LedgerState) (tx : BookTx) (a : Accepted) (p : PrincipalId) : Prop :=
  agreedBy c tx.signatures (sigPayload s.logId s.domainId a.prepared.id) p

/-- **Every signer agreed to this transition**, for this ledger. -/
theorem signers_signed {c : BatchContext} {s : LedgerState} {tx : BookTx} {a : Accepted}
    (h : Carried c s tx a) : ∀ p ∈ tx.deal.signers, Agreed c s tx a p := by
  have formed := h.opened
  have auth := h.authenticOk
  simp only [authenticate, bind_ok, each_ok] at auth
  obtain ⟨_, all, _⟩ := auth
  intro p hp
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  have lt : i < tx.signatures.length := formed.formed.2.1 ▸ (List.getElem?_eq_some_iff.mp hi).1
  have one := all (p, tx.signatures[i]) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hi, List.getElem?_eq_getElem lt⟩))
  cases at_ : tx.signatures[i] with
  | none => simp only [checkPlace, at_, require_ok] at one; exact .inl one
  | some sig =>
    simp only [checkPlace, at_, bind_ok, checkSignature, require_ok] at one
    obtain ⟨_, _, _, holds⟩ := one
    exact .inr ⟨sig, List.mem_filterMap.mpr ⟨_, at_ ▸ List.getElem_mem lt, rfl⟩, by rw [← formed.home.1, ← formed.home.2]; exact holds⟩

/-- **Every statement a transition relies on was signed by all its signers**, for this ledger. -/
theorem statements_signed {c : BatchContext} {s : LedgerState} {tx : BookTx} {a : Accepted} (h : Carried c s tx a) :
    ∀ x ∈ a.statements, statementDigest x.2 = .ok x.1 ∧ x.2.logId = tx.deal.logId ∧ x.2.domainId = tx.deal.domainId ∧
      ∀ p ∈ x.2.signers, ∃ sig, Signed c x.1 p sig := by
  have auth := h.authenticOk
  simp only [authenticate, bind_ok, each_ok] at auth
  obtain ⟨_, _, _, _, all⟩ := auth
  intro x hx
  obtain ⟨⟨digest, st⟩, _, one⟩ := collect_mem all hx
  simp only [checkStatement, bind_ok, recode_ok, require_ok, each_ok, Except.ok.injEq] at one
  obtain ⟨d, hd, _, named, _, home, _, shape, _, signed, rfl⟩ := one
  refine ⟨named ▸ hd, home.1, home.2, fun p hp => ?_⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  have lt : i < st.signatures.length := shape.2.2.2.1 ▸ (List.getElem?_eq_some_iff.mp hi).1
  have one := signed (p, st.signatures[i]) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hi, List.getElem?_eq_getElem lt⟩))
  exact ⟨st.signatures[i], (require_ok.mp one).2⟩

/-! ## Leave -/

/-- What `h` has heard is what its program answered to this very transition (`Question` + `Mine`). -/
def Says (c : BatchContext) (tx : BookTx) (a : Accepted) (h : Heard) : Prop :=
  ∃ question mine raw,
    encodeLedgerCbor (told c tx.deal a.prepared a.statements a.loaded).question = .ok question ∧
    encodeLedgerCbor ((told c tx.deal a.prepared a.statements a.loaded).mine h.contract) = .ok mine ∧
    c.answers h.contract.ask.program h.contract.ask.fuel question mine = .ok raw ∧
    decodeAs Read.word raw = .ok h.said

/-- `p` gave leave for this give: they agreed to the whole transition, or are a thing whose program answered with the give. -/
def Leave (c : BatchContext) (s : LedgerState) (tx : BookTx) (a : Accepted) (g : Give) (p : PrincipalId) : Prop :=
  (Agreed c s tx a p ∧ g ∈ tx.deal.gives) ∨ ∃ h ∈ a.heard, h.contract.id = p ∧ Says c tx a h ∧ g ∈ h.said.gives

section leave
variable {c : BatchContext} {s : LedgerState} {tx : BookTx} {a : Accepted} (h : Carried c s tx a)
include h

/-- **A thing is what its program says**: every answer that counted came from the program that the ask agreed to. -/
theorem answered_by_its_program {x : Heard} (hx : x ∈ a.heard) :
    Says c tx a x ∧ x.contract.ask ∈ tx.deal.asks ∧ x.contract.id = x.contract.ask.at_ := by
  obtain ⟨_, each_⟩ := ask_ok h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨t, answer, ht, put_, hears⟩ := each_ i x hi
  have is := hears.contract
  subst is
  have there := List.mem_of_getElem? ht
  refine ⟨?_, ?_⟩
  · unfold putQuestion at put_
    simp only [bind_ok, recode_ok] at put_
    obtain ⟨question, hq, mine, hm, raw, hr, _, _, read⟩ := put_
    exact ⟨question, mine, raw, hq, hm, hr, hears.said ▸ read⟩
  · obtain ⟨⟨q, br⟩, hj, ok⟩ := collect_mem h.reads.contracts there
    simp only [readContract, Except.ok.injEq] at ok
    rw [← ok]
    exact ⟨(List.of_mem_zip hj).1, rfl⟩

/-- Whoever has a say in the transition agreed to it: as a signer, or as a thing that answered yes. -/
def Spoke (c : BatchContext) (s : LedgerState) (tx : BookTx) (a : Accepted) (p : PrincipalId) : Prop :=
  Agreed c s tx a p ∨ ∃ h ∈ a.heard, h.contract.id = p ∧ Says c tx a h

theorem speaks_spoke {p : PrincipalId} (speaks : Speaks tx.deal a.loaded p) : Spoke c s tx a p := by
  rcases speaks with signs | asked
  · exact .inl (signers_signed h p signs)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp asked
    obtain ⟨len, each_⟩ := ask_ok h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
    have at_ : i < a.heard.length := len ▸ (List.getElem?_eq_some_iff.mp hi).1
    have there := List.getElem?_eq_getElem at_
    obtain ⟨t', _, ht', _, hears⟩ := each_ i _ there
    cases hi.symm.trans ht'
    have mem := List.mem_of_getElem? there
    exact .inr ⟨_, mem, congrArg (·.id) hears.contract, (answered_by_its_program h mem).1⟩

/-- **Nobody uses up what somebody else may want to carry out**: whoever's account the mark lies at signed, or is a thing whose program answered
    that it takes the mark. -/
theorem once_by_leave : Agreed c s tx a tx.deal.once.at_ ∨ ∃ x ∈ a.heard, x.contract.id = tx.deal.once.at_ ∧ Says c tx a x ∧ x.said.agrees = .deal := by
  rcases h.once with signs | ⟨x, hx, is, once⟩
  · exact .inl (signers_signed h _ signs)
  · exact .inr ⟨x, hx, is, (answered_by_its_program h hx).1, once⟩

/-- **Nobody issues in another's name**: an asset is defined only by the leave of its issuer (signed, or a program that answered `.deal`). -/
theorem defined_by_leave {d : ResourceDescriptor} (hd : d ∈ tx.deal.definitions) :
    Agreed c s tx a d.issuerPrincipalId ∨ ∃ x ∈ a.heard, x.contract.id = d.issuerPrincipalId ∧ Says c tx a x ∧ x.said.agrees = .deal := by
  have dec : decides tx.deal a.heard d.issuerPrincipalId = true := h.defines d hd
  simp only [decides, decide_eq_true_eq] at dec
  rcases dec with signs | ⟨x, hx, is, agrees⟩
  · exact .inl (signers_signed h _ signs)
  · exact .inr ⟨x, hx, is, (answered_by_its_program h hx).1, agrees⟩

private theorem gives_are {g : Give} (hg : g ∈ a.settled.gives) : g ∈ tx.deal.gives ∨ g ∈ a.heard.flatMap (·.said.gives) := by
  rw [h.gives] at hg
  exact List.mem_append.mp hg

private theorem heard_leave {g : Give} (hg : g ∈ a.heard.flatMap (·.said.gives)) : ∃ x ∈ a.heard, Leave c s tx a g x.contract.id ∧
    ∃ src, tx.deal.sources[g.from_]? = some src ∧ heardFrom (a.allowed s tx.deal) x.contract src = .ok () := by
  obtain ⟨i, x, hi, _, hx, _, al⟩ := heard_give h hg
  have mem := List.mem_of_getElem? hi
  exact ⟨x, mem, .inr ⟨x, mem, rfl, (answered_by_its_program h mem).1, hx⟩, al.own⟩

/-- **Whatever leaves an account leaves it by its owner's leave for that very give.** -/
theorem gives_by_leave {g : Give} (hg : g ∈ a.settled.gives) {k : AccountKey} (from_ : tx.deal.sources[g.from_]? = some (.account k)) :
    Leave c s tx a g k.1 := by
  rcases gives_are h hg with hg | hg
  · have signs := h.reads.leave g hg
    simp only [checkGiver, from_, require_ok] at signs
    exact .inl ⟨signers_signed h _ signs, hg⟩
  · obtain ⟨x, _, leave, src, is, own⟩ := heard_leave h hg
    cases from_.symm.trans is
    simp only [heardFrom, require_ok] at own
    exact own ▸ leave

omit h in
theorem mint_ok {l : Ledgered} {speaks : PrincipalId → Bool} {y : SupplyOf} {p : PrincipalId} (ok : mayMint l speaks y p = .ok ()) :
    ∃ d, l.definitions y.resourceId = some d ∧ (d.mintedBy = .issuer ∨ y.resourceId ∈ l.brought.map (·.resourceId)) ∧ speaks d.issuerPrincipalId = true := by
  unfold mayMint at ok
  split at ok
  · cases ok
  · rename_i d hd
    simp only [bind_ok, require_ok] at ok
    obtain ⟨_, may, _, issuer⟩ := ok
    exact ⟨d, hd, may, issuer⟩

/-- **Nothing is made of an asset but as its definition lets it be**: by the leave of its issuer for that very give, and of
    one whose issuer may not make more only in the transition that defines it. -/
theorem made_by_leave {g : Give} (hg : g ∈ a.settled.gives) {y : SupplyOf} (from_ : tx.deal.sources[g.from_]? = some (.supply y)) :
    ∃ d, a.next.definition? y.resourceId = some d ∧
      (d.mintedBy = .issuer ∨ y.resourceId ∈ tx.deal.definitions.map (·.resourceId)) ∧ Leave c s tx a g d.issuerPrincipalId := by
  have known : ∀ d, (s.ledgered tx.deal).definitions y.resourceId = some d → a.next.definition? y.resourceId = some d := fun d e => by
    rw [LedgerState.definition?, (carried_deals h).definitions]; exact e
  rcases gives_are h hg with hg | hg
  · have ok := h.reads.leave g hg
    simp only [checkGiver, from_] at ok
    obtain ⟨d, hd, may, issuer⟩ := mint_ok ok
    exact ⟨d, known d hd, may, .inl ⟨signers_signed h _ (of_decide_eq_true issuer), hg⟩⟩
  · obtain ⟨x, _, leave, src, is, own⟩ := heard_leave h hg
    cases from_.symm.trans is
    obtain ⟨d, hd, may, issuer⟩ := mint_ok (show mayMint (s.ledgered tx.deal) (· == x.contract.id) y (assetPrincipal y.resourceId) = .ok () from own)
    exact ⟨d, known d hd, may, (beq_iff_eq.mp issuer) ▸ leave⟩

end leave

/-! ## Balances -/

/-- That what a source names has the length of an id. -/
def Source.sized : Source → Prop
  | .account k => k.1.size = 32 ∧ k.2.size = 32
  | .supply x => x.what.size = 32

/-- That every id a deal names something by has the length of one. Whatever was read from bytes has it (`read_sized`). -/
structure Sized (d : Deal) : Prop where
  sources : ∀ x ∈ d.sources, x.sized
  asks : ∀ q ∈ d.asks, q.at_.size = 32
  pays : ∀ q ∈ d.asks, ∀ p ∈ q.pays, p.of_.size = 32

structure SizedOwn (o : Own) : Prop where
  freezes : ∀ f ∈ o.freezes, f.of_.resourceId.size = 32

theorem listed_read {α : Type} {read : CborVal → Result α} {v : CborVal} {xs : List α} (h : Read.list read v = .ok xs) : ∀ x ∈ xs, ∃ w, read w = .ok x := by
  unfold Read.list at h
  split at h
  · rename_i vs
    induction vs generalizing xs with
    | nil => cases h; simp
    | cons y ys ih =>
      simp only [List.mapM_cons, bind_ok] at h
      obtain ⟨x, hx, rest, hr, e⟩ := h
      cases e
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨y, hx⟩
      · exact ih hr z hz
  · cases h

theorem digest_size {v : CborVal} {d : Digest32} (h : Read.digest v = .ok d) : d.size = 32 := by
  simp only [Read.digest, bind_ok] at h
  obtain ⟨b, _, h⟩ := h
  split at h
  · cases h; simp_all
  · cases h

theorem opt_size {v : CborVal} {o : Option Digest32} (h : Read.opt Read.digest v = .ok o) : ∀ d ∈ o, d.size = 32 := by
  unfold Read.opt at h
  split at h
  · cases h; nofun
  · intro d hd
    cases hv : Read.digest v with
    | error => rw [hv] at h; cases h
    | ok e => rw [hv] at h; cases h; cases hd; exact digest_size hv

/-- **Whatever was read from bytes names everybody by an id**, so nobody has to look at that again. -/
theorem read_sized {v : CborVal} {d : Deal} (h : Read.deal v = .ok d) : Sized d := by
  simp only [Read.deal, bind_ok] at h
  obtain ⟨fs, _, h⟩ := h
  split at h
  · simp only [bind_ok] at h
    obtain ⟨sources, hs, gives, _, _, _, asks, hq, h⟩ := h
    have same : d.sources = sources ∧ d.asks = asks := by
      repeat (obtain ⟨_, _, h⟩ := h)
      exact ⟨rfl, rfl⟩
    refine ⟨fun x m => ?_, fun q m => ?_, fun q m p mp => ?_⟩
    · obtain ⟨w, hw⟩ := listed_read hs _ (same.1 ▸ m)
      simp only [Read.source, bind_ok] at hw
      obtain ⟨_, _, hw⟩ := hw
      split at hw
      · obtain ⟨_, _, hw⟩ := bind_ok.mp hw
        split at hw
        · obtain ⟨p, hp, hw⟩ := bind_ok.mp hw
          obtain ⟨r, hr, hw⟩ := bind_ok.mp hw
          cases hw; exact ⟨digest_size hp, digest_size hr⟩
        · cases hw
      · obtain ⟨y, hy, hw⟩ := bind_ok.mp hw
        cases hw
        simp only [Read.supplyOf, bind_ok] at hy
        obtain ⟨_, _, hy⟩ := hy
        split at hy
        · obtain ⟨r, hr, hy⟩ := bind_ok.mp hy
          obtain ⟨u, _, hy⟩ := bind_ok.mp hy
          cases hy
          show (SupplyOf.what _).size = 32
          unfold SupplyOf.what
          split
          · exact digest_size hr
          · exact (markedId_size _ _).trans (sha256_size _)
        · cases hy
      · cases hw
    · obtain ⟨w, hw⟩ := listed_read hq q (same.2 ▸ m)
      simp only [Read.ask, bind_ok] at hw
      obtain ⟨_, _, hw⟩ := hw
      split at hw
      · simp only [bind_ok] at hw
        obtain ⟨t, ht, hw⟩ := hw
        have : q.at_ = t := by
          repeat (obtain ⟨_, _, hw⟩ := hw)
          rfl
        exact this ▸ digest_size ht
      · cases hw
    · obtain ⟨w, hw⟩ := listed_read hq q (same.2 ▸ m)
      simp only [Read.ask, bind_ok] at hw
      obtain ⟨_, _, hw⟩ := hw
      split at hw
      · simp only [bind_ok] at hw
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, pays, hp, hw⟩ := hw
        have : q.pays = pays := by
          repeat (obtain ⟨_, _, hw⟩ := hw)
          rfl
        obtain ⟨u, hu⟩ := listed_read hp p (this ▸ mp)
        simp only [Read.pays, bind_ok] at hu
        obtain ⟨_, _, hu⟩ := hu
        split at hu
        · simp only [bind_ok] at hu
          obtain ⟨r, hr, _, _, hu⟩ := hu
          cases hu; exact digest_size hr
        · cases hu
      · cases hw
  · cases h

theorem read_sized_own {v : CborVal} {o : Own} (h : Read.own v = .ok o) : SizedOwn o := by
  simp only [Read.own, bind_ok] at h
  obtain ⟨fs, _, h⟩ := h
  split at h
  · simp only [bind_ok] at h
    obtain ⟨_, _, _, _, freezes, hf, heq⟩ := h
    cases heq
    refine ⟨fun f m => ?_⟩
    obtain ⟨w, hw⟩ := listed_read hf f m
    simp only [Read.freeze, bind_ok] at hw
    obtain ⟨_, _, hw⟩ := hw
    split at hw
    · simp only [bind_ok] at hw
      obtain ⟨_, _, r, hr, _, _, _, _, _, _, hw⟩ := hw
      cases hw; exact digest_size hr
    · cases hw
  · cases h

/-- Who is meant by a place is one principal. -/
theorem placeOf_inj {p q : PrincipalId} (hp : p.size = 32) (hq : q.size = 32) (h : placeOf p = placeOf q) : p = q := by
  have folds : ∀ (xs ys : List UInt8) (m n : Nat), xs.length = ys.length →
      xs.foldl (fun n x => n * 256 + x.toNat) m = ys.foldl (fun n x => n * 256 + x.toNat) n → m = n ∧ xs = ys := by
    intro xs
    induction xs with
    | nil => intro ys m n long e; cases ys with | nil => exact ⟨e, rfl⟩ | cons => cases long
    | cons x xs ih =>
      intro ys m n long e
      cases ys with
      | nil => cases long
      | cons y ys =>
        obtain ⟨here, rest⟩ := ih ys _ _ (by simpa using long) e
        dsimp only at here
        have := x.toNat_lt
        have := y.toNat_lt
        exact ⟨by omega, by rw [rest, UInt8.toNat_inj.mp (show x.toNat = y.toNat by omega)]⟩
  unfold placeOf fromBigEndian at h
  rw [← Array.foldl_toList, ← Array.foldl_toList] at h
  exact ByteArray.ext (Array.toList_inj.mp (folds _ _ 0 0 (show p.data.toList.length = q.data.toList.length from hp.trans hq.symm) h).2)

private theorem drawn_from {srcs : List Source} {gs : List Give} {k : AccountKey} (h : 0 < takenOut srcs gs k) : ∃ g ∈ gs, srcs[g.from_]? = some (.account k) := by
  refine Classical.byContradiction fun no => ?_
  have : takenOut srcs gs k = 0 := sum_zero fun p hp => ite_eq_right fun e => no ?_
  · omega
  · obtain ⟨g, hg, hp⟩ := List.mem_flatMap.mp hp
    refine ⟨g, hg, ?_⟩
    unfold Give.drawn at hp
    split at hp
    · rename_i j is
      rw [List.mem_singleton] at hp; subst hp
      exact is.trans (congrArg (fun k => some (Source.account k)) e)
    · cases hp

section balances
variable {c : BatchContext} {s : LedgerState} {tx : BookTx} {a : Accepted} (h : Carried c s tx a)
include h

/-- What a deal names people by was read from bytes. -/
theorem accepted_sized : Sized tx.deal := by
  have back := h.opened.reads
  unfold readsBack at back
  split at back
  · split at back
    · rename_i bytes _ d read
      simp only [decide_eq_true_eq] at back
      subst back
      unfold decodeAs at read
      split at read
      · exact read_sized read
      · cases read
    · cases back
  · cases back

/-- **Accounts move by what the gives say, and no other account moves**, and what is taken out was there before. -/
theorem accounts_exact (good : Good s) (k : AccountKey) :
    balanceOf a.next.accounts k + takenOut tx.deal.sources a.settled.gives k = balanceOf s.accounts k + paidIn a.loaded.lots a.settled.gives k ∧
    takenOut tx.deal.sources a.settled.gives k ≤ balanceOf s.accounts k := by
  obtain ⟨_, each_, most⟩ := accounts_step good (carried_deals h)
  exact ⟨each_ k, most k⟩

/-- **A balance falls only by its owner's leave**: through a give from that very account, which its owner agreed to, or which the
    program that speaks for the thing it belongs to answered with (`answered_by_its_program`). -/
theorem balance_falls_by_leave (good : Good s) {k : AccountKey} (less : balanceOf a.next.accounts k < balanceOf s.accounts k) :
    ∃ g ∈ a.settled.gives, tx.deal.sources[g.from_]? = some (.account k) ∧ Leave c s tx a g k.1 := by
  have moved := accounts_exact h good k
  obtain ⟨g, hg, from_⟩ := drawn_from (srcs := tx.deal.sources) (gs := a.settled.gives) (k := k) (by omega)
  exact ⟨g, hg, from_, gives_by_leave h hg from_⟩

end balances

end ChronologLedger
