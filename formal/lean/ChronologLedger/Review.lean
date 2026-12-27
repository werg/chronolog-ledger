import ChronologLedger.Authorization

/-!
# What somebody is shown before they sign (`packages/kit/src/review.ts`, `packages/page/src/approval.ts`)

The approval window works out from a transition's bytes what it does, and asks for a signature. Here is the same sum, and what it is worth: **whatever the
programs answer, no more leaves somebody than what they were shown** (`no_more_leaves`), and where accounts are asked that keep to their wish, what was
shown is just what happens, for everybody (`just_what_was_shown`). What the window is told of rows that were laid may come from an older state, since of a
row only the amount ever changes; it has to be true of whose they are, and of what (`Honest`).

Each line keeps both its ends. A sum over several parties at once would hide what goes from one of them to another.
-/

namespace ChronologLedger
namespace Review

/-- What the window is told of rows that were laid: whose each is, and of what. -/
abbrev Look := Digest32 → Option AccountKey

/-- Where something comes from. -/
inductive Origin where
  /-- What somebody has free. -/
  | free (k : AccountKey)
  /-- A row that was laid. -/
  | laid (k : AccountKey)
  /-- It is made here. -/
  | made (x : SupplyOf)
  deriving DecidableEq
def Origin.owner : Origin → Option PrincipalId
  | .free k | .laid k => some k.1
  | .made _ => none
def Origin.what : Origin → ResourceId
  | .free k | .laid k => k.2
  | .made x => x.what

def origin (look : Look) : RowSource → Option Origin
  | .balance k => some (.free k)
  | .row id => (look id).map .laid
  | .supply x => some (.made x)

/-- One line of what is shown: so much, from there to there. -/
structure Line where
  from_ : Origin
  amount : Nat
  to_ : Dest
  /-- Whether it arrives with nothing attached. What somebody else may take back is not counted as something they get. -/
  free : Bool
  deriving DecidableEq

def line (look : Look) (sources : List RowSource) (g : Go) : Option Line :=
  (sources[g.row]?.bind (origin look)).map fun o => ⟨o, g.amount.val, g.to_, g.laid.isNone⟩
/-- All lines, or nothing if one of them can't be explained: then nobody is asked. -/
def lines (look : Look) (sources : List RowSource) (gs : List Go) : Option (List Line) := gs.mapM (line look sources)

/-- What leaves what somebody has free of something. -/
def leaves (k : AccountKey) (ls : List Line) : Nat := (ls.map fun l => if l.from_ = .free k then l.amount else 0).sum
/-- What is added to it. -/
def arrives (k : AccountKey) (ls : List Line) : Nat := (ls.map fun l => if l.free = true ∧ l.to_ = .one k.1 ∧ l.from_.what = k.2 then l.amount else 0).sum
/-- What goes from somebody to anybody else, whoever that is, line by line. -/
def goesOut (p : PrincipalId) (ls : List Line) : List Line := ls.filter fun l => l.from_.owner = some p ∧ l.to_ ≠ .one p

/-- A take that the wish of an account names, as the kernel has it once the account answered with it. An account that says "to ask `i`" is refused. -/
def Gives.go (sources : List RowSource) (x : Gives) : Option Go := do
  let to_ ← match x.to_ with | .one p => some (Dest.one p) | .supply y => some (.supply y) | .ask _ => none
  return { row := x.row, amount := x.amount, by_ := .empty, to_, laid := x.laid, mints := mintsOf sources x.row, place := 0 }

/-- What the window is told is true of the rows there are: whose, and of what. -/
def Honest (look : Look) (laid : LaidRows) : Prop :=
  ∀ id k, look id = some k → ∀ r ∈ laid.lookup id, k = (principalOf r.owner, resourceOf r.what)

/-! ## The sums are the kernel's -/

theorem paidInto_append (xs ys : List (AccountKey × Nat)) (k : AccountKey) : paidInto (xs ++ ys) k = paidInto xs k + paidInto ys k := by
  simp [paidInto]

theorem lines_cons {look : Look} {sources : List RowSource} {g : Go} {gs : List Go} {ls : List Line} (h : lines look sources (g :: gs) = some ls) :
    ∃ l rest, line look sources g = some l ∧ lines look sources gs = some rest ∧ ls = l :: rest := by
  simp only [lines, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨l, hl, rest, hr, rfl⟩ := h
  exact ⟨l, rest, hl, hr, rfl⟩

theorem lines_append {look : Look} {sources : List RowSource} : ∀ {gs hs : List Go} {ls ms : List Line},
    lines look sources gs = some ls → lines look sources hs = some ms → lines look sources (gs ++ hs) = some (ls ++ ms)
  | [], _, _, _, h, h' => by cases h; exact h'
  | g :: gs, hs, ls, ms, h, h' => by
    obtain ⟨l, rest, hl, hr, rfl⟩ := lines_cons h
    have := lines_append hr h'
    simp only [lines] at this ⊢
    simp [List.mapM_cons, hl, this]

/-- What a line says of its origin. -/
theorem line_is {look : Look} {sources : List RowSource} {g : Go} {l : Line} (h : line look sources g = some l) :
    ∃ x, sources[g.row]? = some x ∧ origin look x = some l.from_ ∧ l.amount = g.amount.val ∧ l.to_ = g.to_ ∧ l.free = g.laid.isNone := by
  simp only [line, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
  obtain ⟨o, ⟨x, hx, ho⟩, rfl⟩ := h
  exact ⟨x, hx, ho, rfl, rfl, rfl⟩

/-- **What is shown as leaving is what the kernel takes out.** -/
theorem leaves_is {look : Look} {sources : List RowSource} (k : AccountKey) : ∀ {gs : List Go} {ls : List Line}, lines look sources gs = some ls →
    leaves k ls = takenOut sources gs k
  | [], ls, h => by cases h; rfl
  | g :: gs, ls, h => by
    obtain ⟨l, rest, hl, hr, rfl⟩ := lines_cons h
    have ih := leaves_is k hr
    obtain ⟨x, hx, ho, amount, _, _⟩ := line_is hl
    have split_ : takenOut sources (g :: gs) k = paidInto (g.drawn sources) k + takenOut sources gs k := by
      simp only [takenOut, List.flatMap_cons, paidInto_append]
    rw [split_, ← ih]
    simp only [leaves, List.map_cons, List.sum_cons]
    congr 1
    unfold Go.drawn
    rw [hx]
    cases x with
    | balance j =>
      simp only [origin, Option.some.injEq] at ho
      simp [← ho, paidInto, amount]
    | row id =>
      simp only [origin, Option.map_eq_some_iff] at ho
      obtain ⟨_, _, ho⟩ := ho
      simp [← ho, paidInto]
    | supply y =>
      simp only [origin, Option.some.injEq] at ho
      simp [← ho, paidInto]

/-- **What is shown as arriving is what the kernel pays in**, if the rows are of what the window was told. -/
theorem arrives_is {look : Look} {sources : List RowSource} {rows : Rows.State} (k : AccountKey) : ∀ {gs : List Go} {ls : List Line}, lines look sources gs = some ls →
    (∀ g ∈ gs, ∀ l, line look sources g = some l → ∃ r, rows[g.row]? = some r ∧ resourceOf r.what = l.from_.what) → arrives k ls = paidIn rows gs k
  | [], ls, h, _ => by cases h; rfl
  | g :: gs, ls, h, same => by
    obtain ⟨l, rest, hl, hr, rfl⟩ := lines_cons h
    have ih := arrives_is k hr fun g hg => same g (List.mem_cons_of_mem _ hg)
    obtain ⟨r, hrow, what⟩ := same g List.mem_cons_self l hl
    obtain ⟨_, _, _, amount, to_, free⟩ := line_is hl
    have split_ : paidIn rows (g :: gs) k = paidInto (g.credits rows) k + paidIn rows gs k := by
      simp only [paidIn, List.flatMap_cons, paidInto_append]
    rw [split_, ← ih]
    simp only [arrives, List.map_cons, List.sum_cons]
    congr 1
    unfold Go.credits
    rw [hrow, free, to_, amount, ← what]
    obtain ⟨p, q⟩ := k
    cases g.laid <;> cases g.to_ <;> simp [paidInto, Prod.ext_iff]

/-- A name for an asset is read back as it was. -/
theorem resourceOf_assetOf {r : ResourceId} (size : r.size = 32) : resourceOf (assetOf r) = r := by
  refine placeOf_inj (bigEndian_size _ _) size ?_
  have := fromBigEndian_lt size
  simp only [placeOf, resourceOf, assetOf, fromBigEndian_bigEndian, Nat.mod_eq_of_lt this]

section
variable {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (h : transition c s tx = .accepted a)
include h

/-- The rows that the kernel loads are of what the window shows. -/
theorem same_asset {look : Look} (honest : Honest look s.laid) {g : Go} {l : Line} (hl : line look tx.body.sources g = some l) :
    ∃ r, a.loaded.rows[g.row]? = some r ∧ resourceOf r.what = l.from_.what := by
  obtain ⟨x, hx, ho, _⟩ := line_is hl
  obtain ⟨r, hr, load⟩ := (accepted_deals h).rests.row hx
  have sized := (accepted_sized h).sources x (List.mem_of_getElem? hx)
  refine ⟨r, hr, ?_⟩
  cases x with
  | balance k =>
    simp only [loadRow, Except.ok.injEq] at load
    simp only [origin, Option.some.injEq] at ho
    subst load
    rw [← ho]; exact resourceOf_assetOf sized.2
  | row id =>
    simp only [loadRow] at load
    simp only [origin, Option.map_eq_some_iff] at ho
    obtain ⟨k, hk, ho⟩ := ho
    split at load
    · rename_i q e
      cases load
      rw [← ho, honest id k hk r e]; rfl
    · cases load
  | supply y =>
    simp only [origin, Option.some.injEq] at ho
    obtain ⟨n, rfl⟩ := unmade_ok load
    rw [← ho]; exact resourceOf_assetOf sized

/-- All that is taken is what the signers wrote, then what the things answered. -/
theorem takes_split : a.settled.takes = tx.body.gos a.prepared.id ++ a.heard.flatMap (·.takes) := by
  have settled := (accepted_stages h).settleOk
  simp only [settleStage, bind_ok, Except.ok.injEq] at settled
  obtain ⟨_, _, _, _, _, _, _, _, _, _, e⟩ := settled
  rw [← e, ← (read_ok (accepted_stages h).readOk).takes]

/-- What the things answered takes nothing from somebody whom none of them speaks for. -/
theorem nothing_by_things {who : PrincipalId} (key : who ∉ a.loaded.things.map (·.id)) (r : ResourceId) :
    takenOut tx.body.sources (a.heard.flatMap (·.takes)) (who, r) = 0 := by
  refine Rows.sum_zero fun p hp => ite_eq_right fun e => ?_
  obtain ⟨g, hg, hp⟩ := List.mem_flatMap.mp hp
  unfold Go.drawn at hp
  split at hp
  · rename_i j is
    rw [List.mem_singleton] at hp; subst hp
    simp only at e; subst e
    have mem : g ∈ a.settled.takes := by rw [takes_split h]; exact List.mem_append_right _ hg
    have mine := (account_by_owner h mem is).1
    obtain ⟨i, x, y, _, ht, _, _, al⟩ := heard_take (accepted_stages h) hg
    have none_ : g.mints = none := by rw [al.mints]; simp [Accepted.allowed, mintsOf, is, RowSource.supply?]
    have by_ := al.by_
    rw [none_] at by_
    exact absurd (List.mem_map.mpr ⟨_, List.mem_of_getElem? ht, by_.symm.trans mine⟩) key
  · cases hp

/-- **Whatever the programs answer, no more leaves somebody than what they were shown**, and they get at least the free amounts shown. `ls` is worked out from
    the transition's bytes alone. The one condition is that they are nobody whom a program speaks for: a key's name is never that of a thing that is asked. -/
theorem no_more_leaves (good : Good s) {look : Look} (honest : Honest look s.laid) {ls : List Line} (shown : lines look tx.body.sources (tx.body.gos a.prepared.id) = some ls)
    {who : PrincipalId} (key : who ∉ a.loaded.things.map (·.id)) (r : ResourceId) :
    balanceOf s.accounts (who, r) + arrives (who, r) ls ≤ balanceOf a.next.accounts (who, r) + leaves (who, r) ls := by
  have exact_ := (accounts_exact h good (who, r)).1
  rw [takes_split h] at exact_
  have out := nothing_by_things h key r
  have both : ∀ gs hs k, takenOut tx.body.sources (gs ++ hs) k = takenOut tx.body.sources gs k + takenOut tx.body.sources hs k := by
    intro gs hs k; simp only [takenOut, List.flatMap_append, paidInto_append]
  have both' : ∀ gs hs k, paidIn a.loaded.rows (gs ++ hs) k = paidIn a.loaded.rows gs k + paidIn a.loaded.rows hs k := by
    intro gs hs k; simp only [paidIn, List.flatMap_append, paidInto_append]
  rw [both, both', out] at exact_
  rw [leaves_is _ shown, arrives_is (rows := a.loaded.rows) _ shown fun g _ l hl => same_asset h honest hl]
  omega

/-- **Where the things that are asked keep to what the window read from their asks, what was shown is just what happens**: to everybody, and to the unit. `ms` are the
    lines of what they let go. -/
theorem just_what_was_shown (good : Good s) {look : Look} (honest : Honest look s.laid) {ls ms : List Line} (shown : lines look tx.body.sources (tx.body.gos a.prepared.id) = some ls)
    (keeps : lines look tx.body.sources (a.heard.flatMap (·.takes)) = some ms) (k : AccountKey) :
    balanceOf s.accounts k + arrives k (ls ++ ms) = balanceOf a.next.accounts k + leaves k (ls ++ ms) := by
  have exact_ := (accounts_exact h good k).1
  have all := lines_append shown keeps
  rw [← takes_split h] at all
  rw [leaves_is _ all, arrives_is (rows := a.loaded.rows) _ all fun g _ l hl => same_asset h honest hl]
  exact exact_.symm

omit h in
/-- **Nothing that goes from one to another is left out**, whoever the other is: also a thing that is asked in the same transition. -/
theorem nothing_hidden {look : Look} {ls : List Line} (shown : lines look tx.body.sources a.settled.takes = some ls) {g : Go} (hg : g ∈ a.settled.takes)
    {k : AccountKey} (from_ : tx.body.sources[g.row]? = some (.balance k)) (away : g.to_ ≠ .one k.1) :
    ∃ l ∈ goesOut k.1 ls, l.from_ = .free k ∧ l.amount = g.amount.val ∧ l.to_ = g.to_ := by
  have : ∀ {gs : List Go} {ls : List Line}, lines look tx.body.sources gs = some ls → g ∈ gs → ∃ l ∈ ls, line look tx.body.sources g = some l := by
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
  obtain ⟨x, hx, ho, amount, to_, _⟩ := line_is is
  cases from_.symm.trans hx
  simp only [origin, Option.some.injEq] at ho
  refine ⟨l, List.mem_filter.mpr ⟨hl, ?_⟩, ho.symm, amount, to_⟩
  simp [← ho, Origin.owner, to_, away]

/-- **Ask spend ceiling over an accepted transition (Spec 18 §6):** for any heard ask `x ∈ a.heard`
    that declared `maxGives = some caps`, whatever its Wasm program returned, the total amount
    `x` moves of any asset `asset` is at most `capOf caps asset`. -/
theorem ask_gives_bounded_step {x : Heard} (hx : x ∈ a.heard) {caps : List GivesCap}
    (hc : x.thing.ask.maxGives = some caps) (asset : Rows.Asset) :
    askMoved a.loaded.rows x.takes asset ≤ capOf caps asset := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨t, _, _, _, hears⟩ := (ask_ok (accepted_stages h)).2.2 i x hi
  have hmg := hears.maxGives
  rw [← hears.thing, hc] at hmg
  exact ask_gives_bounded hmg asset
end

end Review
end ChronologLedger
