import ChronologLedger.WeightedQuorum

/-!
What a ledger's members decide by their votes (docs/specs/10-MEMBER-CONSENSUS.md §3 to §6), for any
members, any weights and any `L` that the liars together don't exceed. A liar may tell each device
something else. An honest member has one word on each question (`OneWord`), and says it to all or not at all.

- §3, one place of a topic: `one_final`, `final_is_most`, `one_most`, `voted_by_honest`, and all together `one_answer`.
- §4, a time that closes: `either_ruled_out`.
- §3, histories: `one_history`, `out_for_good`, `never_both`, `one_order`, and closings `one_closing`.
- How fast: `one_exchange`.
- §6, a root that is signed, and shown by a sample of its votes: `one_state`, `lucky_draws`.

That the engine settles a place once, and only with what is `Allowed`, is assumed. It is Malachite's, and in the models.
-/

namespace ChronologLedger.Places

variable {α β : Type} [DecidableEq β]

/-- What a device has of the members' words on one question: each one's, or none so far. -/
abbrev Votes (α β : Type) := α → Option β
/-- The weight behind an answer. -/
def behind (roster : List α) (w : α → Nat) (v : Votes α β) (b : β) : Nat := weightOf roster w (fun x => v x == some b)
/-- The weight of all whose word is there. -/
def heard (roster : List α) (w : α → Nat) (v : Votes α β) : Nat := weightOf roster w (fun x => (v x).isSome)
/-- More than `(n + 3 L) / 2` for one answer: it is final by votes. -/
abbrev Final (roster : List α) (w : α → Nat) (L : Nat) (v : Votes α β) (b : β) : Prop := (roster.map w).sum + 3 * L < 2 * behind roster w v b
/-- Whoever isn't a liar has said the same to both devices, if both have heard it. -/
def OneWord (roster : List α) (liar : α → Bool) (u v : Votes α β) : Prop :=
  ∀ x ∈ roster, liar x = false → ∀ a b, u x = some a → v x = some b → a = b

/-- **No two answers are final**, whatever two devices have heard. -/
theorem one_final (roster : List α) (w : α → Nat) (liar : α → Bool) (L : Nat) (few : weightOf roster w liar ≤ L) {u v : Votes α β}
    (word : OneWord roster liar u v) {a b : β} (ha : Final roster w L u a) (hb : Final roster w L v b) : a = b := by
  unfold Final behind at ha hb
  obtain ⟨x, mem, xa, xb, honest, _⟩ := weighted_quorum_honest roster w _ _ liar (((roster.map w).sum + 3 * L) / 2 + 1) L
    (by omega : _ ≤ weightOf roster w (fun x => u x == some a)) (by omega : _ ≤ weightOf roster w (fun x => v x == some b)) (by omega) few
  exact word x mem honest a b (by simpa using xa) (by simpa using xb)

/-- **What is final for anybody has more than half of the votes in every set that leaves out no more than may lie.** So nothing else can be
    proposed where votes didn't agree, however late messages are. -/
theorem final_is_most (roster : List α) (w : α → Nat) (liar : α → Bool) (L : Nat) (few : weightOf roster w liar ≤ L) {u v : Votes α β}
    (word : OneWord roster liar u v) (enough : (roster.map w).sum ≤ heard roster w v + L) {a : β} (final : Final roster w L u a) :
    heard roster w v < 2 * behind roster w v a := by
  unfold Final behind at final
  unfold heard at enough ⊢
  unfold behind
  have both := weightOf_union_inter roster w (fun x => u x == some a) (fun x => (v x).isSome)
  have all := weightOf_le_total roster w (fun x => (u x == some a) || (v x).isSome)
  have split := weightOf_split roster w (fun x => (u x == some a) && (v x).isSome) liar
  have lie := weightOf_mono roster w (fun x => ((u x == some a) && (v x).isSome) && liar x) liar (fun x _ h => (Bool.and_eq_true _ _).mp h |>.2)
  have same := weightOf_mono roster w (fun x => ((u x == some a) && (v x).isSome) && !liar x) (fun x => v x == some a) (fun x mem h => by
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h.1.2
    simp [hb, word x mem h.2 a b h.1.1 hb])
  omega

/-- No two answers have more than half of the same votes. -/
theorem one_most (roster : List α) (w : α → Nat) (v : Votes α β) {a b : β}
    (ha : heard roster w v < 2 * behind roster w v a) (hb : heard roster w v < 2 * behind roster w v b) : a = b := by
  unfold heard behind at ha hb
  have both := weightOf_union_inter roster w (fun x => v x == some a) (fun x => v x == some b)
  have all := weightOf_mono roster w (fun x => (v x == some a) || (v x == some b)) (fun x => (v x).isSome) (fun x _ h => by
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h <;> simp [h])
  obtain ⟨x, _, h, _⟩ := weightOf_pos roster w (fun x => (v x == some a) && (v x == some b)) (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact Option.some.inj (h.1.symm.trans h.2)

/-- **Whatever more than `L` say, an honest member says.** So nothing that can't come next is ever final, no list of those present brings
    somebody in by liars alone, and a root that more than `L` signed was signed by somebody who had worked it out. -/
theorem voted_by_honest (roster : List α) (w : α → Nat) (liar says : α → Bool) (L : Nat) (few : weightOf roster w liar ≤ L)
    (more : L < weightOf roster w says) : ∃ x ∈ roster, says x = true ∧ liar x = false := by
  have split := weightOf_split roster w says liar
  have lie := weightOf_mono roster w (fun x => says x && liar x) liar (fun x _ h => (Bool.and_eq_true _ _).mp h |>.2)
  obtain ⟨x, mem, h, _⟩ := weightOf_pos roster w (fun x => says x && !liar x) (by omega)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨x, mem, h⟩

/-- What the engine may settle a place with: somebody had the votes of all but `L`, and `b` is the one that more than half of these name, if there is one. -/
def Allowed (roster : List α) (w : α → Nat) (L : Nat) (v : Votes α β) (b : β) : Prop :=
  (roster.map w).sum ≤ heard roster w v + L ∧ ∀ c, heard roster w v < 2 * behind roster w v c → c = b
/-- Final by votes for one of those who looked, or settled. `views` has what every device ever held, at any time: also two of the same member,
    and one before and after it was started anew. -/
def Decided (roster : List α) (w : α → Nat) (L : Nat) (views : List (Votes α β)) (settled : Option β) (b : β) : Prop :=
  (∃ v ∈ views, Final roster w L v b) ∨ settled = some b

/-- **A place has one answer**, whoever looks, whenever, and whether votes made it final or the engine settled it. -/
theorem one_answer (roster : List α) (w : α → Nat) (liar : α → Bool) (L : Nat) (few : weightOf roster w liar ≤ L) (views : List (Votes α β))
    (word : ∀ u ∈ views, ∀ v ∈ views, OneWord roster liar u v) (settled : Option β) (fair : ∀ b, settled = some b → ∃ v ∈ views, Allowed roster w L v b)
    {a b : β} (ha : Decided roster w L views settled a) (hb : Decided roster w L views settled b) : a = b := by
  have mixed : ∀ {a b : β}, (∃ v ∈ views, Final roster w L v a) → settled = some b → a = b := by
    intro a b ⟨u, mu, final⟩ s
    obtain ⟨v, mv, enough, only⟩ := fair b s
    exact only a (final_is_most roster w liar L few (word u mu v mv) enough final)
  rcases ha with x | x <;> rcases hb with y | y
  · obtain ⟨⟨u, mu, fu⟩, v, mv, fv⟩ := And.intro x y
    exact one_final roster w liar L few (word u mu v mv) fu fv
  · exact mixed x y
  · exact (mixed y x).symm
  · exact Option.some.inj (x.symm.trans y)

omit [DecidableEq β] in
/-- **A time closes without those who are away.** `q` lets an entry in and `r` keeps it out. Whoever has heard all but `L` on it can tell that
    nobody will ever have enough to let it in, or that nobody will to keep it out. -/
theorem either_ruled_out (roster : List α) (w : α → Nat) (liar : α → Bool) (L q r : Nat) (few : weightOf roster w liar ≤ L)
    (apart : (roster.map w).sum + 3 * L < q + r) (v : Votes α Bool) (enough : (roster.map w).sum ≤ heard roster w v + L) :
    (∀ u : Votes α Bool, OneWord roster liar u v → behind roster w u true < q) ∨ (∀ u : Votes α Bool, OneWord roster liar u v → behind roster w u false < r) := by
  -- What anybody can have for an answer: those heard here with it, the liars, and those who weren't heard
  have most : ∀ (c : Bool) (u : Votes α Bool), OneWord roster liar u v → behind roster w u c + heard roster w v ≤ behind roster w v c + L + (roster.map w).sum := by
    intro c u word
    unfold behind heard
    have both := weightOf_union_inter roster w (fun x => u x == some c) (fun x => (v x).isSome)
    have all := weightOf_le_total roster w (fun x => (u x == some c) || (v x).isSome)
    have split := weightOf_split roster w (fun x => (u x == some c) && (v x).isSome) liar
    have lie := weightOf_mono roster w (fun x => ((u x == some c) && (v x).isSome) && liar x) liar (fun x _ h => (Bool.and_eq_true _ _).mp h |>.2)
    have same := weightOf_mono roster w (fun x => ((u x == some c) && (v x).isSome) && !liar x) (fun x => v x == some c) (fun x mem h => by
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h.1.2
      simp [hb, word x mem h.2 c b h.1.1 hb])
    omega
  have sum : behind roster w v true + behind roster w v false = heard roster w v := by
    have split := weightOf_split roster w (fun x => (v x).isSome) (fun x => v x == some true)
    have t := weightOf_mono roster w (fun x => v x == some true) (fun x => (v x).isSome && v x == some true) (fun x _ h => by
      simp only [beq_iff_eq] at h; simp [h])
    have t' := weightOf_mono roster w (fun x => (v x).isSome && v x == some true) (fun x => v x == some true) (fun x _ h => ((Bool.and_eq_true _ _).mp h).2)
    have f := weightOf_mono roster w (fun x => v x == some false) (fun x => (v x).isSome && !(v x == some true)) (fun x _ h => by
      simp only [beq_iff_eq] at h; simp [h])
    have f' := weightOf_mono roster w (fun x => (v x).isSome && !(v x == some true)) (fun x => v x == some false) (fun x _ h => by
      cases hv : v x with
      | none => simp [hv] at h
      | some b => cases b <;> simp_all)
    unfold behind heard
    omega
  by_cases yes : behind roster w v true + L + (roster.map w).sum < q + heard roster w v
  · exact .inl fun u word => by have := most true u word; omega
  · exact .inr fun u word => by have := most false u word; omega

/-! ## Histories -/

/-- An entry, as far as its place goes. -/
structure Dated where
  atMs : Nat
  id : Nat
deriving DecidableEq

/-- By date, then id. -/
def Before (a b : Dated) : Prop := a.atMs < b.atMs ∨ a.atMs = b.atMs ∧ a.id < b.id
instance (a b : Dated) : Decidable (Before a b) := by unfold Before; infer_instance
/-- The dates rise in every topic's history: `comesNext` lets nothing else in. -/
abbrev Rises (h : List Dated) : Prop := h.Pairwise Before

theorem Before.irrefl (a : Dated) : ¬ Before a a := by unfold Before; omega
theorem Before.trans {a b c : Dated} (x : Before a b) (y : Before b c) : Before a c := by unfold Before at *; omega
theorem Before.total {a b : Dated} (x : ¬ Before a b) (y : ¬ Before b a) : a = b := by
  cases a; cases b; simp only [Before, Dated.mk.injEq] at *; omega

/-- **What a history has passed never comes back**, however it goes on. -/
theorem out_for_good {h more : List Dated} (rises : Rises (h ++ more)) {e last : Dated} (here : last ∈ h) (passed : Before e last) (out : e ∉ h) : e ∉ h ++ more := by
  intro mem
  rcases List.mem_append.mp mem with m | m
  · exact out m
  · exact Before.irrefl e (passed.trans ((List.pairwise_append.mp rises).2.2 last here e m))

/-- Two histories with the same entries are one. -/
theorem same_entries : ∀ {g h : List Dated}, Rises g → Rises h → (∀ e, e ∈ g ↔ e ∈ h) → g = h
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, same => absurd ((same b).mpr List.mem_cons_self) List.not_mem_nil
  | a :: _, [], _, _, same => absurd ((same a).mp List.mem_cons_self) List.not_mem_nil
  | a :: g, b :: h, rg, rh, same => by
    have ⟨ag, rg'⟩ := List.pairwise_cons.mp rg
    have ⟨bh, rh'⟩ := List.pairwise_cons.mp rh
    have e : a = b := by
      rcases List.mem_cons.mp ((same a).mp List.mem_cons_self) with e | m
      · exact e
      rcases List.mem_cons.mp ((same b).mpr List.mem_cons_self) with e | m'
      · exact e.symm
      exact absurd ((bh a m).trans (ag b m')) (Before.irrefl b)
    subst e
    refine congrArg (a :: ·) (same_entries rg' rh' fun e => ⟨fun m => ?_, fun m => ?_⟩)
    · rcases List.mem_cons.mp ((same e).mp (List.mem_cons_of_mem _ m)) with rfl | m'
      · exact absurd (ag _ m) (Before.irrefl _)
      · exact m'
    · rcases List.mem_cons.mp ((same e).mpr (List.mem_cons_of_mem _ m)) with rfl | m'
      · exact absurd (bh _ m) (Before.irrefl _)
      · exact m'

/-- A topic's history as it can stand on some device: each entry is the answer in the place after those before it. -/
inductive Grown (answer : List Dated → Dated → Prop) : List Dated → Prop
  | start : Grown answer []
  | next {h : List Dated} {e : Dated} : Grown answer h → answer h e → Grown answer (h ++ [e])

private theorem Grown.at {answer : List Dated → Dated → Prop} {k : List Dated} (grown : Grown answer k) :
    ∀ {g t : List Dated} {x : Dated}, k = g ++ x :: t → answer g x := by
  induction grown with
  | start => intro g t x e; simp at e
  | @next h e _ a ih =>
    intro g t x eq
    rcases List.eq_nil_or_concat t with rfl | ⟨t', y, rfl⟩
    · obtain ⟨rfl, e'⟩ := List.append_inj' eq rfl
      cases e'; exact a
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at eq
      exact ih (List.append_inj' eq rfl).1

/-- **Of two histories of a topic one is the beginning of the other**, since each place has one answer (`one_answer`). -/
theorem one_history {answer : List Dated → Dated → Prop} (one : ∀ h a b, answer h a → answer h b → a = b) {g h : List Dated}
    (gg : Grown answer g) (gh : Grown answer h) : g <+: h ∨ h <+: g := by
  induction gg with
  | start => exact .inl List.nil_prefix
  | @next g e _ a ih =>
    rcases ih with ⟨t, rfl⟩ | p
    · cases t with
      | nil => exact .inr (by simp)
      | cons x t => exact .inl ⟨t, by rw [one g e x a (gh.at rfl)]; simp⟩
    · exact .inr (p.trans (List.prefix_append _ _))

/-- Where only what is dated after the last one is an answer, the dates rise. -/
theorem grown_rises {answer : List Dated → Dated → Prop} (comesNext : ∀ h e, answer h e → ∀ l ∈ h.getLast?, Before l e) {h : List Dated}
    (grown : Grown answer h) : Rises h := by
  induction grown with
  | start => exact List.Pairwise.nil
  | @next h e _ a ih =>
    refine List.pairwise_append.mpr ⟨ih, List.pairwise_singleton _ _, fun x m y my => ?_⟩
    rw [List.mem_singleton.mp my]
    rcases List.eq_nil_or_concat h with rfl | ⟨h', l, rfl⟩
    · exact absurd m List.not_mem_nil
    rw [List.concat_eq_append] at *
    have le := comesNext _ e a l (by simp)
    rcases List.mem_append.mp m with m | m
    · exact ((List.pairwise_append.mp ih).2.2 x m l List.mem_cons_self).trans le
    · exact List.mem_singleton.mp m ▸ le

/-- A topic is closed up to `t` once anything not before `t` is final there: the closing itself or a later entry that got the place. -/
def ClosedTo (t : Dated) (h : List Dated) : Prop := ∃ l ∈ h, ¬ Before l t
/-- What is final in a topic before `t`. -/
def upTo (t : Dated) (h : List Dated) : List Dated := h.filter (Before · t)

/-- **Whoever has a topic closed up to a time has the same of it up to there**, whatever closed it for them. So there is one state for each time. -/
theorem one_closing {answer : List Dated → Dated → Prop} (one : ∀ h a b, answer h a → answer h b → a = b)
    (comesNext : ∀ h e, answer h e → ∀ l ∈ h.getLast?, Before l e) {g h : List Dated} (gg : Grown answer g) (gh : Grown answer h) {t : Dated}
    (cg : ClosedTo t g) (ch : ClosedTo t h) : upTo t g = upTo t h := by
  have way : ∀ {g h : List Dated}, Rises h → ClosedTo t g → g <+: h → upTo t g = upTo t h := by
    intro g h rises ⟨l, ml, late⟩ ⟨more, e⟩
    subst e
    have : more.filter (Before · t) = [] := List.filter_eq_nil_iff.mpr fun m mm => by
      simp only [decide_eq_true_eq]
      exact fun b => late (((List.pairwise_append.mp rises).2.2 l ml m mm).trans b)
    simp [upTo, this]
  rcases one_history one gg gh with p | p
  · exact way (grown_rises comesNext gh) cg p
  · exact (way (grown_rises comesNext gg) ch p).symm

/-- What a device may sign as the state at `t`: it has every topic closed up to there, and works the state out from what it has of each. -/
def Knows {γ : Type} (answer : Nat → List Dated → Dated → Prop) (topics : List Nat) (t : Dated) (state : List (List Dated) → γ) (r : γ) : Prop :=
  ∃ h : Nat → List Dated, (∀ i ∈ topics, Grown (answer i) (h i) ∧ ClosedTo t (h i)) ∧ r = state (topics.map fun i => upTo t (h i))

/-- **One state for one time.** An honest member signs only what the device it signs with knows. That is all it has to keep to: it needs no memory of
    what it signed, on this device or another. So two states that more than `L` signed each are one. -/
theorem one_state (roster : List α) (w : α → Nat) (liar : α → Bool) (L : Nat) (few : weightOf roster w liar ≤ L)
    {answer : Nat → List Dated → Dated → Prop} (one : ∀ i h a b, answer i h a → answer i h b → a = b)
    (comesNext : ∀ i h e, answer i h e → ∀ l ∈ h.getLast?, Before l e) {topics : List Nat} {t : Dated} {γ : Type} {state : List (List Dated) → γ}
    (signed : α → γ → Bool) (careful : ∀ x ∈ roster, liar x = false → ∀ r, signed x r = true → Knows answer topics t state r) {r s : γ}
    (hr : L < weightOf roster w (signed · r)) (hs : L < weightOf roster w (signed · s)) : r = s := by
  obtain ⟨x, mx, sx, hx⟩ := voted_by_honest roster w liar (signed · r) L few hr
  obtain ⟨y, my, sy, hy⟩ := voted_by_honest roster w liar (signed · s) L few hs
  obtain ⟨g, gg, rfl⟩ := careful x mx hx r sx
  obtain ⟨h, gh, rfl⟩ := careful y my hy s sy
  exact congrArg state (List.map_congr_left fun i m => one_closing (one i) (comesNext i) (gg i m).1 (gh i m).1 (gg i m).2 (gh i m).2)

/-- In: final in every topic it writes. -/
def In (topics : List Nat) (histories : Nat → List Dated) (e : Dated) : Prop := ∀ t ∈ topics, e ∈ histories t
/-- Out: some topic it writes has gone past its date without it. -/
def Out (topics : List Nat) (histories : Nat → List Dated) (e : Dated) : Prop := ∃ t ∈ topics, e ∉ histories t ∧ ∃ last ∈ histories t, Before e last

/-- **Nothing is in for one device and out for another**, in however many topics and whichever of them each has looked at. -/
theorem never_both {answer : Nat → List Dated → Dated → Prop} (one : ∀ t h a b, answer t h a → answer t h b → a = b)
    (comesNext : ∀ t h e, answer t h e → ∀ l ∈ h.getLast?, Before l e) {topics : List Nat} {g h : Nat → List Dated}
    (gg : ∀ t ∈ topics, Grown (answer t) (g t)) (gh : ∀ t ∈ topics, Grown (answer t) (h t)) {e : Dated} (i : In topics g e) : ¬ Out topics h e := by
  intro ⟨t, m, out, last, here, passed⟩
  rcases one_history (one t) (gg t m) (gh t m) with ⟨_, p⟩ | ⟨more, p⟩
  · exact out (p ▸ List.mem_append_left _ (i t m))
  · have rises := grown_rises (comesNext t) (gg t m)
    rw [← p] at rises
    exact out_for_good rises here passed out (p ▸ i t m)

/-- **Nobody stands in the way of an entry that all honest members name**, where more than five times as many vote as may lie. -/
theorem one_exchange (roster : List α) (w : α → Nat) (liar : α → Bool) (L : Nat) (few : weightOf roster w liar ≤ L) (most : 5 * L < (roster.map w).sum)
    (v : Votes α β) (b : β) (all : ∀ x ∈ roster, liar x = false → v x = some b) : Final roster w L v b := by
  have split := weightOf_split roster w (fun _ => true) liar
  have whole : weightOf roster w (fun _ => true) = (roster.map w).sum := by
    rw [weightOf, List.filter_eq_self.mpr fun _ _ => rfl]
  have l := weightOf_mono roster w (fun x => true && liar x) liar (fun x _ h => (Bool.and_eq_true _ _).mp h |>.2)
  have h := weightOf_mono roster w (fun x => true && !liar x) (fun x => v x == some b) (fun x m h => by simp [all x m (by simpa using h)])
  unfold Final behind
  omega

private theorem put (e : Dated) : ∀ {h : List Dated}, Rises h → ∃ g, Rises g ∧ ∀ x, x ∈ g ↔ x = e ∨ x ∈ h
  | [], _ => ⟨[e], List.pairwise_singleton _ _, by simp⟩
  | a :: h, r => by
    have ⟨ah, rh⟩ := List.pairwise_cons.mp r
    by_cases ea : Before e a
    · exact ⟨e :: a :: h, List.pairwise_cons.mpr ⟨fun x m => (List.mem_cons.mp m).elim (· ▸ ea) fun m => ea.trans (ah x m), r⟩, by simp⟩
    by_cases ae : Before a e
    · obtain ⟨g, rg, mem⟩ := put e rh
      refine ⟨a :: g, List.pairwise_cons.mpr ⟨fun x m => ?_, rg⟩, fun x => by simp only [List.mem_cons, mem, or_left_comm]⟩
      rcases (mem x).mp m with rfl | m
      · exact ae
      · exact ah x m
    · exact ⟨a :: h, r, fun x => by simp [Before.total ea ae]⟩

private theorem together : ∀ {a b : List Dated}, Rises a → Rises b → ∃ g, Rises g ∧ ∀ x, x ∈ g ↔ x ∈ a ∨ x ∈ b
  | [], b, _, rb => ⟨b, rb, by simp⟩
  | e :: a, b, ra, rb => by
    obtain ⟨g, rg, mem⟩ := together (List.pairwise_cons.mp ra).2 rb
    obtain ⟨k, rk, mem'⟩ := put e rg
    exact ⟨k, rk, fun x => by simp only [mem', mem, List.mem_cons, or_assoc]⟩

/-- **One order fits all topics.** However many histories there are, one list has all their entries by date, and each history is what that list
    has of its topic. So entries over several topics can't wait for each other in a circle. -/
theorem one_order : ∀ {histories : List (List Dated)}, (∀ h ∈ histories, Rises h) →
    ∃ all, Rises all ∧ (∀ e, e ∈ all ↔ ∃ h ∈ histories, e ∈ h) ∧ ∀ h ∈ histories, h = all.filter (· ∈ h)
  | histories, rise => by
    have ⟨all, r, mem⟩ : ∃ all, Rises all ∧ ∀ e, e ∈ all ↔ ∃ h ∈ histories, e ∈ h := by
      induction histories with
      | nil => exact ⟨[], List.Pairwise.nil, by simp⟩
      | cons h hs ih =>
        obtain ⟨g, rg, mem⟩ := ih fun k m => rise k (List.mem_cons_of_mem _ m)
        obtain ⟨all, r, mem'⟩ := together (rise h List.mem_cons_self) rg
        exact ⟨all, r, fun e => by simp [mem', mem]⟩
    refine ⟨all, r, mem, fun h m => same_entries (rise h m) (r.sublist List.filter_sublist) fun e => ?_⟩
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun x => ⟨(mem e).mpr ⟨h, m, x⟩, x⟩, And.right⟩

/-! ## A root shown by a sample of its votes

Whoever carries a root out makes a tree with one place for each member, in the order of the list. At a member's place it says how many votes
stand before theirs. A draw is a number below `S`, the votes there are said to be, and is answered by the vote that this number falls on. The
hash of all that makes the draws, so whoever wants others has to make another tree. -/

/-- What can be answered: `start` is what the tree says stands before each member, true or not, and `signed` those whose vote there really is. -/
def answered (roster : List α) (w start : α → Nat) (signed : α → Bool) (d : Nat) : Bool := roster.any fun x => signed x && (decide (start x ≤ d) && decide (d < start x + w x))
/-- All ways in which `k` draws can fall. -/
def draws (S : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => (List.range S).flatMap fun d => (draws S k).map (d :: ·)

private theorem in_range (a b : Nat) : ∀ S, ((List.range S).filter fun d => decide (a ≤ d) && decide (d < a + b)).length ≤ min b (S - a)
  | 0 => by simp
  | S + 1 => by
    have ih := in_range a b S
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases h : a ≤ S ∧ S < a + b
    · simp only [List.filter_cons, h, decide_true, Bool.and_self, List.filter_nil, ite_true, List.length_cons, List.length_nil]; omega
    · have : (decide (a ≤ S) && decide (S < a + b)) = false := by simpa using h
      simp only [List.filter_cons, this, List.filter_nil, Bool.false_eq_true, ite_false, List.length_nil]; omega

private theorem filter_or {γ : Type} (l : List γ) (p q : γ → Bool) : (l.filter fun x => p x || q x).length ≤ (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x l ih => cases hp : p x <;> cases hq : q x <;> simp [hp, hq] <;> omega

/-- Lies about how many stand before whom win nothing: no more draws can be answered than there are votes. -/
theorem few_answers (roster : List α) (w start : α → Nat) (signed : α → Bool) (S : Nat) :
    ((List.range S).filter (answered roster w start signed)).length ≤ weightOf roster w signed := by
  induction roster with
  | nil => simp [answered, weightOf]
  | cons x xs ih =>
    have one := in_range (start x) (w x) S
    have or_ := filter_or (List.range S) (fun d => signed x && (decide (start x ≤ d) && decide (d < start x + w x))) (answered xs w start signed)
    have e : answered (x :: xs) w start signed = fun d => (signed x && (decide (start x ≤ d) && decide (d < start x + w x))) || answered xs w start signed d := by
      funext d; simp [answered]
    rw [e]
    simp only [weightOf] at ih ⊢
    cases hs : signed x
    · simp only [hs, Bool.false_and, Bool.false_or, List.filter_cons, Bool.false_eq_true, ite_false] at ih ⊢; exact ih
    · simp only [hs, Bool.true_and, List.filter_cons, ite_true, List.map_cons, List.sum_cons] at or_ ⊢; omega

theorem draws_length (S : Nat) : ∀ k, (draws S k).length = S ^ k
  | 0 => rfl
  | k + 1 => by simp [draws, List.length_flatMap, draws_length S k, Nat.pow_succ, Nat.mul_comm, List.map_const', List.sum_replicate_nat]

private theorem all_answered (S : Nat) (p : Nat → Bool) : ∀ k, ((draws S k).filter (·.all p)).length = ((List.range S).filter p).length ^ k
  | 0 => by simp [draws, List.filter_cons]
  | k + 1 => by
    have ih := all_answered S p k
    have one : ∀ l : List Nat, ((l.flatMap fun d => (draws S k).map (d :: ·)).filter (·.all p)).length = (l.filter p).length * ((List.range S).filter p).length ^ k := by
      intro l
      induction l with
      | nil => simp
      | cons d l il =>
        rw [List.flatMap_cons, List.filter_append, List.length_append, il, List.filter_map, List.length_map]
        cases hp : p d
        · simp [Function.comp_def, hp]
        · have : ((fun x : List Nat => x.all p) ∘ (d :: ·)) = fun x => x.all p := by funext x; simp [hp]
          rw [this, ih, List.filter_cons_of_pos hp, List.length_cons, Nat.succ_mul, Nat.add_comm]
    rw [draws, one, Nat.pow_succ, Nat.mul_comm]

/-- **How often a false root gets through.** Where votes of no more than `P` are really there, at most `P ^ k` of the `S ^ k` ways in which `k` draws
    can fall are answered, whatever the tree says. Every member has one place in it: with two, a single vote could answer for twice its weight. -/
theorem lucky_draws (roster : List α) (w start : α → Nat) (signed : α → Bool) (S P k : Nat) (few : weightOf roster w signed ≤ P) :
    ((draws S k).filter (·.all (answered roster w start signed))).length ≤ P ^ k ∧ (draws S k).length = S ^ k :=
  ⟨all_answered S _ k ▸ Nat.pow_le_pow_left (Nat.le_trans (few_answers roster w start signed S) few) k, draws_length S k⟩

/-- **The list of a period is the same for everybody.** Two devices whose settled authority histories
    grew by one rule and closed through the period's cutoff `cut` derive the exact same validator list. -/
theorem one_period_list {answer : List Dated → Dated → Prop}
    (one : ∀ h a b, answer h a → answer h b → a = b)
    (comesNext : ∀ h e, answer h e → ∀ l ∈ h.getLast?, Before l e)
    {g h : List Dated} {cut : Dated} {δ : Type} (listOf : List Dated → δ)
    (gg : Grown answer g) (gh : Grown answer h) (cg : ClosedTo cut g) (ch : ClosedTo cut h) :
    listOf (upTo cut g) = listOf (upTo cut h) :=
  congrArg listOf (one_closing one comesNext gg gh cg ch)

private theorem draw_len (S : Nat) : ∀ k d, d ∈ draws S k → d.length = k
  | 0, d, h => by simp [draws] at h; subst h; rfl
  | k + 1, d, h => by
    simp only [draws, List.mem_flatMap, List.mem_map] at h
    obtain ⟨x, _, xs, hxs, rfl⟩ := h
    simp [draw_len S k xs hxs]

private theorem flatMap_filter_split (l : List Nat) (p : Nat → Bool) (f : Nat → List (List Nat)) (q : List Nat → Bool)
    (ct cf : Nat) (ht : ∀ x, p x = true → ((f x).filter q).length = ct)
    (hf : ∀ x, p x = false → ((f x).filter q).length = cf) :
    ((l.flatMap f).filter q).length = (l.filter p).length * ct + (l.filter fun x => !p x).length * cf := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, ih]
    cases hp : p x
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ite_false, Bool.not_false, ite_true, List.length_cons, hf x hp]
      rw [Nat.succ_mul]
      omega
    · simp only [List.filter_cons, hp, ite_true, Bool.not_true, Bool.false_eq_true, ite_false, List.length_cons, ht x hp]
      rw [Nat.succ_mul]
      omega

/-- Binomial coefficient `C(k, m)` (ways to pick `m` positions out of `k`). -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, m + 1 => choose k m + choose k (m + 1)

/-- **How seldom a drawn group has too many liars.** From a pool of `S` eligible validators where at
    most `P` lie, out of all `S ^ k` draws of length `k`, at most `choose k m * P ^ m * S ^ (k - m)`
    contain `m` or more liars. -/
theorem bad_group_draws (liar : Nat → Bool) (S P : Nat)
    (few : ((List.range S).filter liar).length ≤ P) :
    ∀ k m, ((draws S k).filter fun d => decide (m ≤ (d.filter liar).length)).length ≤
      choose k m * P ^ m * S ^ (k - m)
  | k, 0 => by
    simpa [choose, draws_length S k] using List.length_filter_le (fun d => decide (0 ≤ (d.filter liar).length)) (draws S k)
  | 0, m + 1 => by
    simp [draws]
  | k + 1, m + 1 => by
    have ih1 := bad_group_draws liar S P few k m
    have ih2 := bad_group_draws liar S P few k (m + 1)
    have hsplit := flatMap_filter_split (List.range S) liar (fun x => (draws S k).map (x :: ·))
      (fun d => decide (m + 1 ≤ (d.filter liar).length))
      ((draws S k).filter fun d => decide (m ≤ (d.filter liar).length)).length
      ((draws S k).filter fun d => decide (m + 1 ≤ (d.filter liar).length)).length
      (fun x hx => by
        rw [List.filter_map, List.length_map]
        congr 1
        refine List.filter_congr fun d _ => ?_
        simp [hx])
      (fun x hx => by
        rw [List.filter_map, List.length_map]
        congr 1
        refine List.filter_congr fun d _ => ?_
        simp [hx])
    rw [draws, hsplit]
    have hfalse : ((List.range S).filter fun x => !liar x).length ≤ S := by
      simpa [List.length_range] using List.length_filter_le (fun x => !liar x) (List.range S)
    have term1 : ((List.range S).filter liar).length * ((draws S k).filter fun d => decide (m ≤ (d.filter liar).length)).length ≤
        choose k m * P ^ (m + 1) * S ^ (k - m) := by
      calc ((List.range S).filter liar).length * ((draws S k).filter fun d => decide (m ≤ (d.filter liar).length)).length
          ≤ P * (choose k m * P ^ m * S ^ (k - m)) := Nat.mul_le_mul few ih1
        _ = choose k m * (P ^ m * P) * S ^ (k - m) := by ac_rfl
        _ = choose k m * P ^ (m + 1) * S ^ (k - m) := by rw [← Nat.pow_succ]
    have term2 : ((List.range S).filter fun x => !liar x).length * ((draws S k).filter fun d => decide (m + 1 ≤ (d.filter liar).length)).length ≤
        choose k (m + 1) * P ^ (m + 1) * S ^ (k - m) := by
      by_cases hmk : m + 1 ≤ k
      · have hexp : k - (m + 1) + 1 = k - m := by omega
        calc ((List.range S).filter fun x => !liar x).length * ((draws S k).filter fun d => decide (m + 1 ≤ (d.filter liar).length)).length
            ≤ S * (choose k (m + 1) * P ^ (m + 1) * S ^ (k - (m + 1))) := Nat.mul_le_mul hfalse ih2
          _ = choose k (m + 1) * P ^ (m + 1) * (S ^ (k - (m + 1)) * S) := by ac_rfl
          _ = choose k (m + 1) * P ^ (m + 1) * S ^ (k - (m + 1) + 1) := by rw [← Nat.pow_succ]
          _ = choose k (m + 1) * P ^ (m + 1) * S ^ (k - m) := by rw [hexp]
      · have hzero : ((draws S k).filter fun d => decide (m + 1 ≤ (d.filter liar).length)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro d hd
          have hlen := draw_len S k d hd
          have hfl := List.length_filter_le liar d
          simp; omega
        rw [hzero, Nat.mul_zero]
        exact Nat.zero_le _
    calc ((List.range S).filter liar).length * ((draws S k).filter fun d => decide (m ≤ (d.filter liar).length)).length
          + ((List.range S).filter fun x => !liar x).length * ((draws S k).filter fun d => decide (m + 1 ≤ (d.filter liar).length)).length
        ≤ choose k m * P ^ (m + 1) * S ^ (k - m) + choose k (m + 1) * P ^ (m + 1) * S ^ (k - m) := Nat.add_le_add term1 term2
      _ = (choose k m + choose k (m + 1)) * P ^ (m + 1) * S ^ (k - m) := by rw [← Nat.add_mul, ← Nat.add_mul]
      _ = choose (k + 1) (m + 1) * P ^ (m + 1) * S ^ ((k + 1) - (m + 1)) := by
          rw [choose, Nat.succ_sub_succ]

end ChronologLedger.Places
