import ChronologLedger.Authorization

/-!
# What somebody is shown before they sign (`packages/kit/src/review.ts`, `packages/page/src/approval.ts`)

The approval window works out from a transition's bytes what it does, and asks for a signature. Here is the same sum, and what it is worth: **whatever the
programs answer, no more leaves somebody than what they were shown** (`no_more_leaves`), and where accounts are asked that keep to their wish, what was
shown is just what happens, for everybody (`just_what_was_shown`). The window needs nothing of the state: the bytes say whose every account is, and of what.

Each line keeps both its ends. A sum over several parties at once would hide what goes from one of them to another.
-/

namespace ChronologLedger
namespace Review

/-- Where something comes from. -/
inductive Origin where
  /-- What somebody has. -/
  | account (k : AccountKey)
  /-- It is made here. -/
  | made (x : SupplyOf)
  deriving DecidableEq
def Origin.owner : Origin → Option PrincipalId
  | .account k => some k.1
  | .made _ => none
def Origin.what : Origin → ResourceId
  | .account k => k.2
  | .made x => x.what

def origin : Source → Origin
  | .account k => .account k
  | .supply x => .made x

/-- One line of what is shown: so much, from there to there. -/
structure Line where
  from_ : Origin
  amount : Nat
  to_ : To
  deriving DecidableEq

def line (sources : List Source) (g : Give) : Option Line := sources[g.from_]?.map fun x => ⟨origin x, g.amount.val, g.to_⟩
/-- All lines, or nothing if one of them can't be explained: then nobody is asked. -/
def lines (sources : List Source) (gs : List Give) : Option (List Line) := gs.mapM (line sources)

/-- What leaves what somebody has of something. -/
def leaves (k : AccountKey) (ls : List Line) : Nat := (ls.map fun l => if l.from_ = .account k then l.amount else 0).sum
/-- What is added to it. -/
def arrives (k : AccountKey) (ls : List Line) : Nat := (ls.map fun l => if l.to_ = .account k.1 ∧ l.from_.what = k.2 then l.amount else 0).sum
/-- What goes from somebody to anybody else, whoever that is, line by line. -/
def goesOut (p : PrincipalId) (ls : List Line) : List Line := ls.filter fun l => l.from_.owner = some p ∧ l.to_ ≠ .account p

/-! ## The sums are the kernel's -/

theorem paidInto_append (xs ys : List (AccountKey × Nat)) (k : AccountKey) : paidInto (xs ++ ys) k = paidInto xs k + paidInto ys k := by
  simp [paidInto]

theorem lines_cons {sources : List Source} {g : Give} {gs : List Give} {ls : List Line} (h : lines sources (g :: gs) = some ls) :
    ∃ l rest, line sources g = some l ∧ lines sources gs = some rest ∧ ls = l :: rest := by
  simp only [lines, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨l, hl, rest, hr, rfl⟩ := h
  exact ⟨l, rest, hl, hr, rfl⟩

theorem lines_append {sources : List Source} : ∀ {gs hs : List Give} {ls ms : List Line},
    lines sources gs = some ls → lines sources hs = some ms → lines sources (gs ++ hs) = some (ls ++ ms)
  | [], _, _, _, h, h' => by cases h; exact h'
  | g :: gs, hs, ls, ms, h, h' => by
    obtain ⟨l, rest, hl, hr, rfl⟩ := lines_cons h
    have := lines_append hr h'
    simp only [lines] at this ⊢
    simp [List.mapM_cons, hl, this]

/-- What a line says of its origin. -/
theorem line_is {sources : List Source} {g : Give} {l : Line} (h : line sources g = some l) :
    ∃ x, sources[g.from_]? = some x ∧ l.from_ = origin x ∧ l.amount = g.amount.val ∧ l.to_ = g.to_ := by
  simp only [line, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨x, hx, rfl, rfl, rfl⟩

/-- **What is shown as leaving is what the kernel takes out.** -/
theorem leaves_is {sources : List Source} (k : AccountKey) : ∀ {gs : List Give} {ls : List Line}, lines sources gs = some ls →
    leaves k ls = takenOut sources gs k
  | [], ls, h => by cases h; rfl
  | g :: gs, ls, h => by
    obtain ⟨l, rest, hl, hr, rfl⟩ := lines_cons h
    have ih := leaves_is k hr
    obtain ⟨x, hx, from_, amount, _⟩ := line_is hl
    have split_ : takenOut sources (g :: gs) k = paidInto (g.drawn sources) k + takenOut sources gs k := by
      simp only [takenOut, List.flatMap_cons, paidInto_append]
    rw [split_, ← ih]
    simp only [leaves, List.map_cons, List.sum_cons]
    congr 1
    unfold Give.drawn
    rw [hx]
    cases x <;> simp [from_, origin, paidInto, amount]

/-- **What is shown as arriving is what the kernel pays in**, if the lots are of what the lines say. -/
theorem arrives_is {sources : List Source} {lots : Strike.State} (k : AccountKey) : ∀ {gs : List Give} {ls : List Line}, lines sources gs = some ls →
    (∀ g ∈ gs, ∀ l, line sources g = some l → ∃ q, lots[g.from_]? = some q ∧ resourceOf q.what = l.from_.what) → arrives k ls = paidIn lots gs k
  | [], ls, h, _ => by cases h; rfl
  | g :: gs, ls, h, same => by
    obtain ⟨l, rest, hl, hr, rfl⟩ := lines_cons h
    have ih := arrives_is k hr fun g hg => same g (List.mem_cons_of_mem _ hg)
    obtain ⟨q, hq, what⟩ := same g List.mem_cons_self l hl
    obtain ⟨_, _, _, amount, to_⟩ := line_is hl
    have split_ : paidIn lots (g :: gs) k = paidInto (g.credits lots) k + paidIn lots gs k := by
      simp only [paidIn, List.flatMap_cons, paidInto_append]
    rw [split_, ← ih]
    simp only [arrives, List.map_cons, List.sum_cons]
    congr 1
    unfold Give.credits
    rw [hq, to_, amount, ← what]
    obtain ⟨p, r⟩ := k
    cases g.to_ <;> simp [paidInto, Prod.ext_iff]

/-- A name for an asset is read back as it was. -/
theorem resourceOf_assetOf {r : ResourceId} (size : r.size = 32) : resourceOf (assetOf r) = r := by
  refine placeOf_inj (bigEndian_size _ _) size ?_
  have := fromBigEndian_lt size
  simp only [placeOf, resourceOf, assetOf, fromBigEndian_bigEndian, Nat.mod_eq_of_lt this]

section
variable {c : BatchContext} {s : LedgerState} {tx : BookTx} {a : Accepted} (h : Carried c s tx a)
include h

/-- The lots that the kernel loads are of what the window shows. -/
theorem same_asset {g : Give} {l : Line} (hl : line tx.deal.sources g = some l) :
    ∃ q, a.loaded.lots[g.from_]? = some q ∧ resourceOf q.what = l.from_.what := by
  obtain ⟨x, hx, from_, _⟩ := line_is hl
  obtain ⟨q, hq, load⟩ := (carried_deals h).rests.lot hx
  have sized := (accepted_sized h).sources x (List.mem_of_getElem? hx)
  refine ⟨q, hq, ?_⟩
  cases x with
  | account k =>
    simp only [loadSource, Except.ok.injEq] at load
    subst load
    rw [from_]; exact resourceOf_assetOf sized.2
  | supply y =>
    obtain ⟨n, rfl⟩ := unmade_ok load
    rw [from_]; exact resourceOf_assetOf sized

/-- What the accounts answered takes nothing from somebody whom none of them speaks for. -/
theorem nothing_by_things {who : PrincipalId} (key : who ∉ a.loaded.contracts.map (·.id)) (r : ResourceId) :
    takenOut tx.deal.sources (a.heard.flatMap (·.said.gives)) (who, r) = 0 := by
  refine sum_zero fun p hp => ite_eq_right fun e => ?_
  obtain ⟨g, hg, hp⟩ := List.mem_flatMap.mp hp
  unfold Give.drawn at hp
  split at hp
  · rename_i j is
    rw [List.mem_singleton] at hp; subst hp
    simp only at e; subst e
    obtain ⟨i, x, _, ht, _, _, al⟩ := heard_give h hg
    obtain ⟨src, at_, own⟩ := al.own
    cases is.symm.trans at_
    simp only [heardFrom, require_ok] at own
    exact key (List.mem_map.mpr ⟨_, List.mem_of_getElem? ht, own.symm⟩)
  · cases hp

/-- **Whatever the programs answer, no more leaves somebody than what they were shown**, and they get at least the amounts shown. `ls` is worked out from
    the transition's bytes alone. The one condition is that they are nobody whom a program speaks for: a key's name is never that of a thing that is asked. -/
theorem no_more_leaves (good : Good s) {ls : List Line} (shown : lines tx.deal.sources tx.deal.gives = some ls)
    {who : PrincipalId} (key : who ∉ a.loaded.contracts.map (·.id)) (r : ResourceId) :
    balanceOf s.accounts (who, r) + arrives (who, r) ls ≤ balanceOf a.next.accounts (who, r) + leaves (who, r) ls := by
  have exact_ := (accounts_exact h good (who, r)).1
  rw [h.gives] at exact_
  have out := nothing_by_things h key r
  have both : ∀ gs hs k, takenOut tx.deal.sources (gs ++ hs) k = takenOut tx.deal.sources gs k + takenOut tx.deal.sources hs k := by
    intro gs hs k; simp only [takenOut, List.flatMap_append, paidInto_append]
  have both' : ∀ gs hs k, paidIn a.loaded.lots (gs ++ hs) k = paidIn a.loaded.lots gs k + paidIn a.loaded.lots hs k := by
    intro gs hs k; simp only [paidIn, List.flatMap_append, paidInto_append]
  rw [both, both', out] at exact_
  rw [leaves_is _ shown, arrives_is (lots := a.loaded.lots) _ shown fun g _ l hl => same_asset h hl]
  omega

/-- **Where the accounts that are asked keep to what the window read from their asks, what was shown is just what happens**: to everybody, and to the unit. `ms` are the
    lines of what they let go. -/
theorem just_what_was_shown (good : Good s) {ls ms : List Line} (shown : lines tx.deal.sources tx.deal.gives = some ls)
    (keeps : lines tx.deal.sources (a.heard.flatMap (·.said.gives)) = some ms) (k : AccountKey) :
    balanceOf s.accounts k + arrives k (ls ++ ms) = balanceOf a.next.accounts k + leaves k (ls ++ ms) := by
  have exact_ := (accounts_exact h good k).1
  have all := lines_append shown keeps
  rw [← h.gives] at all
  rw [leaves_is _ all, arrives_is (lots := a.loaded.lots) _ all fun g _ l hl => same_asset h hl]
  exact exact_.symm

omit h in
/-- **Nothing that goes from one to another is left out**, whoever the other is: also a thing that is asked in the same transition. -/
theorem nothing_hidden {ls : List Line} (shown : lines tx.deal.sources a.settled.gives = some ls) {g : Give} (hg : g ∈ a.settled.gives)
    {k : AccountKey} (from_ : tx.deal.sources[g.from_]? = some (.account k)) (away : g.to_ ≠ .account k.1) :
    ∃ l ∈ goesOut k.1 ls, l.from_ = .account k ∧ l.amount = g.amount.val ∧ l.to_ = g.to_ := by
  have : ∀ {gs : List Give} {ls : List Line}, lines tx.deal.sources gs = some ls → g ∈ gs → ∃ l ∈ ls, line tx.deal.sources g = some l := by
    intro gs
    induction gs with
    | nil => intro _ _ m; cases m
    | cons x gs ih =>
      intro ls e m
      obtain ⟨l, rest, hl, hr, rfl⟩ := lines_cons e
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨l, List.mem_cons_self, hl⟩
      · obtain ⟨l', m', e'⟩ := ih hr m; exact ⟨l', List.mem_cons_of_mem _ m', e'⟩
  obtain ⟨l, hl, is⟩ := this shown hg
  obtain ⟨x, hx, ho, amount, to_⟩ := line_is is
  cases from_.symm.trans hx
  refine ⟨l, List.mem_filter.mpr ⟨hl, ?_⟩, ho, amount, to_⟩
  simp [ho, origin, Origin.owner, to_, away]

/-- A contract that was asked is asked what the deal says, in the deal's order. -/
theorem asked_as {i : Nat} {t : Contract} (ht : a.loaded.contracts[i]? = some t) : tx.deal.asks[i]? = some t.ask ∧ t.id = t.ask.at_ := by
  have lenC := collect_length h.reads.contracts
  have ilt : i < (tx.deal.asks.zip a.prepared.brings).length := lenC ▸ (List.getElem?_eq_some_iff.mp ht).1
  obtain ⟨ab, hab⟩ : ∃ ab, (tx.deal.asks.zip a.prepared.brings)[i]? = some ab := ⟨_, List.getElem?_eq_getElem ilt⟩
  obtain ⟨t', ht', ok⟩ := collect_get h.reads.contracts hab
  cases ht.symm.trans ht'
  obtain ⟨hask, _⟩ := List.getElem?_zip_eq_some.mp hab
  simp only [readContract, Except.ok.injEq] at ok
  subst ok
  exact ⟨hask, rfl⟩

/-- **A contract that nobody can read lets go only what the deal alone says it could** (`mayLeave` in `review.ts`), whatever it answers. Each give of it is out of a place that the
    deal names and that is its own, or of an asset that it issues, and goes to somebody whom its ask names for just that asset, or is destroyed. How much at most,
    `ask_gives_bounded_step` says. So a window can show somebody all that could leave a contract before it runs. -/
theorem lets_go_only_shown {x : Heard} (hx : x ∈ a.heard) {g : Give} (hg : g ∈ x.said.gives) :
    ∃ src, tx.deal.sources[g.from_]? = some src ∧
      (match src with
        | .account k => k.1 = x.contract.id
        | .supply y => ∃ d, (s.ledgered tx.deal).definitions y.resourceId = some d ∧ d.issuerPrincipalId = x.contract.id) ∧
      ∀ p, g.to_ = .account p → ∃ q ∈ x.contract.ask.pays, q.to_ = p ∧ q.of_ = (origin src).what := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨t, _, ht, _, hears⟩ := (ask_ok h).2 i x hi
  have asked := List.mem_of_getElem? (asked_as h (hears.contract ▸ ht : a.loaded.contracts[i]? = some x.contract)).1
  have al : Allows (a.allowed s tx.deal) x.contract g := hears.contract ▸ hearGive_ok (hearGives_each hears.gives g hg)
  obtain ⟨src, at_, own⟩ := al.own
  have at_ : tx.deal.sources[g.from_]? = some src := at_
  refine ⟨src, at_, ?_, fun p e => ?_⟩
  · cases src with
    | account k => simpa only [heardFrom, require_ok] using own
    | supply y =>
      obtain ⟨d, known, _, issuer⟩ := mint_ok (show mayMint (s.ledgered tx.deal) (· == x.contract.id) y (assetPrincipal y.resourceId) = .ok () from own)
      exact ⟨d, known, by simpa using issuer⟩
  · obtain ⟨q, hq, what, to_⟩ := al.pays p e
    have hl : line tx.deal.sources g = some ⟨origin src, g.amount.val, g.to_⟩ := by simp [line, at_]
    obtain ⟨lot, there, same⟩ := same_asset h hl
    exact ⟨q, hq, to_, (resourceOf_assetOf ((accepted_sized h).pays _ asked q hq)).symm.trans ((congrArg resourceOf (what lot there)).trans same)⟩

/-- So a contract of which the deal names nothing lets nothing go. -/
theorem nothing_named_nothing_goes {x : Heard} (hx : x ∈ a.heard)
    (none_ : ∀ src ∈ tx.deal.sources, ∃ k, src = .account k ∧ k.1 ≠ x.contract.id) : x.said.gives = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun g hg => ?_
  obtain ⟨src, at_, own, _⟩ := lets_go_only_shown h hx hg
  obtain ⟨k, rfl, other⟩ := none_ src (List.mem_of_getElem? at_)
  exact other own

/-- **Ask spend ceiling over an accepted transition (Spec 18 §6):** for any heard ask `x ∈ a.heard`
    that declared `maxGives = some caps`, whatever its Wasm program returned, the total amount
    `x` moves of any asset `asset` is at most `capOf caps asset`. -/
theorem ask_gives_bounded_step {x : Heard} (hx : x ∈ a.heard) {caps : List GivesCap}
    (hc : x.contract.ask.maxGives = some caps) (asset : Strike.Asset) :
    askMoved a.loaded.lots x.said.gives asset ≤ capOf caps asset := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨t, _, _, _, hears⟩ := (ask_ok h).2 i x hi
  have named : t.ask.maxGives = some caps := by rw [← hears.contract]; exact hc
  exact ask_gives_bounded (a := a.allowed s tx.deal) named hears.gives asset
end

end Review
end ChronologLedger
