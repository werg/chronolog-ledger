import ChronologLedger.Book
import ChronologLedger.Accounting

/-!
# What every accepted transition keeps, and what a history of them keeps

For any programs, whatever they answer, and any signature verifier. `Good` is the ledger's invariant: one row for each account and
each laid row, nothing in them but of assets that are defined and units that were made, no unit twice, and supply records that say
what lies there. Every accepted transition keeps it (`good_next`), so it holds after any run of them.

The one hypothesis is `NoCollision`: that SHA-256 gives different ids to the different things that one transition makes and the
ledger has.
-/

namespace ChronologLedger

open Rows (takenFrom sum_zero)

/-! ## The stages of an accepted transition -/

structure Stages (c : BatchContext) (s : LedgerState) (e : Entry) (a : Accepted) : Prop where
  syntaxOk : syntaxStage c s e = .ok a.prepared
  authenticOk : authenticate c e.deal e.signatures a.prepared.id = .ok a.statements
  readOk : readStage s e.deal a.prepared = .ok a.loaded
  askOk : askStage c s e.deal a.prepared a.statements a.loaded = .ok a.heard
  settleOk : settleStage c s e a.loaded a.heard = .ok a.settled
  fuelIs : a.fuel = c.counted e
  nextIs : a.next = commit s e.deal a.prepared a.loaded a.settled

theorem accepted_stages {c : BatchContext} {s : LedgerState} {e : Entry} {a : Accepted}
    (h : transition c s e = .accepted a) : Stages c s e a := by
  unfold transition at h
  simp only at h
  repeat' split at h
  all_goals first | contradiction | skip
  cases h
  exact ⟨by assumption, by assumption, by assumption, by assumption, by assumption, rfl, rfl⟩

/-- A refused transition leaves the state as it was. -/
theorem refused_unchanged (c : BatchContext) (s : LedgerState) (e : Entry)
    (h : ∀ a, transition c s e ≠ .accepted a) : (transition c s e).state s = s := by
  cases ht : transition c s e with
  | accepted a => exact absurd ht (h a)
  | rejected => rfl

/-! ## What the stages read -/

structure Formed (c : BatchContext) (s : LedgerState) (e : Entry) (p : Prepared) : Prop where
  home : e.deal.logId = s.logId ∧ e.deal.domainId = s.domainId
  /-- Its home can look up what it rests on, if others check it. -/
  atHome : forHome c = .ok ()
  /-- Whoever signed for these rules alone is bound by no others. -/
  only : ∀ r ∈ e.own.rules, r = c.rules
  /-- What it counts is no more than one entry may. -/
  counted : c.count e ≤ c.maxFuel
  /-- A new money book is announced only where the rules name one. -/
  stays : e.own.book = true → c.bookFrom.isSome = true
  ownFits : e.own.fits
  bounds : withinBounds c e p.id
  shows : c.shownSize ≤ e.deal.shows
  formed : wellFormed e.deal e.signatures
  shapes : checkRowShapes e.deal = .ok ()
  freezes : checkFreezeShapes e.own = .ok ()
  asks : checkAskShapes e.deal = .ok ()
  ownNamed : ownHash e.own = .ok p.ownDigest
  named : txId e.deal p.ownDigest = .ok p.id
  planned : planId e.deal p.ownDigest = .ok p.plan
  brings : resolveBrings e.deal.asks e.brings = .ok p.brings
  uses : p.uses = c.uses e.deal e.own p.id
  reads : readsBack e.deal = true ∧ readsBackOwn e.own = true
  shown : canBeShown c e p.id
  first : ¬s.done e.deal.once
  says : onlySayers e.deal p.id
  window : (∀ t ∈ e.deal.validFromMs, t ≤ c.effectiveTimeMs) ∧ ∀ t ∈ e.deal.validUntilMs, c.effectiveTimeMs ≤ t
  tried : checkOnce e.deal c.effectiveTimeMs = .ok ()

theorem syntax_ok {c : BatchContext} {s : LedgerState} {e : Entry} {p : Prepared}
    (h : syntaxStage c s e = .ok p) : Formed c s e p := by
  simp only [syntaxStage, bind_ok, require_ok, recode_ok] at h
  obtain ⟨_, reads, ownDigest, ownNamed, id, named, plan, planned, _, only, _, counted, _, atHome, _, stays, _, ownFits, _, freezes, _, ⟨bounds, shown⟩, _, home, _, begun, _, window, _, tried, _, shows, _, formed, _, shapes, _, asks, _, says, brings, hbrings, _, first, h⟩ := h
  simp only [Except.ok.injEq] at h
  subst h
  exact ⟨home, atHome, only, counted, stays, ownFits, bounds, shows, formed, shapes, freezes, asks, ownNamed, named, planned, hbrings, rfl, reads, shown, first, says, ⟨begun, window⟩, tried⟩

/-! ## What the book let through

Everything below rests on this alone and on nothing that the rules checked. -/

/-- That it was signed as it stands, for this ledger and this time, and is new. -/
structure Opened (c : BatchContext) (s : LedgerState) (tx : BookTx) (p : Prepared) : Prop where
  home : tx.deal.logId = s.logId ∧ tx.deal.domainId = s.domainId
  fits : tx.deal.fits
  formed : wellFormed tx.deal tx.signatures
  shapes : checkRowShapes tx.deal = .ok ()
  asks : checkAskShapes tx.deal = .ok ()
  ownIs : p.ownDigest = tx.own
  named : txId tx.deal tx.own = .ok p.id
  planned : planId tx.deal tx.own = .ok p.plan
  brings : resolveBrings tx.deal.asks tx.brings = .ok p.brings
  reads : readsBack tx.deal = true
  first : ¬s.done tx.deal.once
  says : onlySayers tx.deal p.id
  window : (∀ t ∈ tx.deal.validFromMs, t ≤ c.effectiveTimeMs) ∧ ∀ t ∈ tx.deal.validUntilMs, c.effectiveTimeMs ≤ t
  tried : checkOnce tx.deal c.effectiveTimeMs = .ok ()

/-- What has a time is tried before it, and not much before. -/
theorem in_time {d : Deal} {now : Nat} (window : ∀ t ∈ d.validUntilMs, now ≤ t) (tried : checkOnce d now = .ok ()) :
    ∀ n, d.once.until_ = some n → now ≤ n * 60000 ∧ n ≤ now / 60000 + oncePeriod := fun n hn => by
  simp only [checkOnce, hn, bind_ok, require_ok] at tried
  obtain ⟨_, ⟨t, ht, le⟩, far⟩ := tried
  exact ⟨Nat.le_trans (window t ht) le, far⟩
theorem Opened.inTime {c : BatchContext} {s : LedgerState} {tx : BookTx} {p : Prepared} (o : Opened c s tx p) :
    ∀ n, tx.deal.once.until_ = some n → c.effectiveTimeMs ≤ n * 60000 ∧ n ≤ c.effectiveTimeMs / 60000 + oncePeriod := in_time o.window.2 o.tried

/-- Whoever has a say in a deal: those who sign it, and the things that are asked. -/
def Speaks (d : Deal) (a : Loaded) (who : PrincipalId) : Prop := who ∈ d.signers ∨ who ∈ a.things.map (·.id)
structure Reads (s : LedgerState) (d : Deal) (p : Prepared) (a : Loaded) : Prop where
  things : collect (readThing s.thingState p.id) (d.asks.zip p.brings).zipIdx = .ok a.things
  defined : ∀ def_ ∈ d.definitions.zipIdx, checkDefinition s d (fun who => who ∈ d.signers ∨ who ∈ a.things.map (·.id)) def_ = .ok ()
  takes : a.takes = d.gos p.id
  rows : loadRows (s.ledgered d) d.sources s.accounts s.laid a.takes = .ok a.rows
  leave : ∀ t ∈ a.takes, checkTake (s.ledgered d) d.signers t = .ok ()
theorem Reads.defines {s : LedgerState} {d : Deal} {p : Prepared} {a : Loaded} (r : Reads s d p a) :
    ∀ def_ ∈ d.definitions, checkDescriptor def_ = .ok () ∧ Speaks d a def_.issuerPrincipalId ∧ ∀ x ∈ s.definitions, x.resourceId ≠ def_.resourceId := fun def_ hd => by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hd
  have := r.defined (def_, i) (List.mk_mem_zipIdx_iff_getElem?.mpr hi)
  simp only [checkDefinition, bind_ok, require_ok, decide_eq_true_eq] at this
  obtain ⟨_, _, _, checked, _, signed, new, _⟩ := this
  exact ⟨checked, signed, new⟩

/-- What the answers are held against in a transition. -/
def Accepted.allowed (a : Accepted) (s : LedgerState) (d : Deal) : Allowed := ⟨s.ledgered d, a.prepared.uses, d.sources, a.loaded.rows, a.heard.map (·.agrees)⟩
/-- What was heard agrees just as far as was answered. -/
theorem heard_agrees {a : Allowed} : ∀ {things : List Thing} {answers : List Word} {n : Nat} {hs : List Heard},
    collect (hearThing a) ((things.zip answers).zipIdx n) = .ok hs → hs.map (·.agrees) = (things.zip answers).map fun x => (x.1.id, x.2.agrees) := by
  intro things answers n hs
  generalize things.zip answers = xs
  induction xs generalizing n hs with
  | nil => intro h; simp only [List.zipIdx_nil, collect, Except.ok.injEq] at h; subst h; rfl
  | cons x xs ih =>
    intro h
    simp only [List.zipIdx_cons, collect, bind_ok, Except.ok.injEq] at h
    obtain ⟨y, one, ys, rest, rfl⟩ := h
    simp only [hearThing, bind_ok, require_ok, Except.ok.injEq] at one
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := one
    exact List.cons_eq_cons.mpr ⟨rfl, ih rest⟩

/-- What the book let through and what it did with it. -/
structure Carried (c : BatchContext) (s : LedgerState) (tx : BookTx) (a : Accepted) : Prop where
  opened : Opened c s tx a.prepared
  authenticOk : authenticate c tx.deal tx.signatures a.prepared.id = .ok a.statements
  reads : Reads s tx.deal a.prepared a.loaded
  heard : ∃ answers, collect (putQuestion c.answers (told c tx.deal a.prepared a.statements a.loaded)) a.loaded.things = .ok answers ∧
    collect (hearThing (a.allowed s tx.deal)) (a.loaded.things.zip answers).zipIdx = .ok a.heard
  once : tx.deal.once.at_ ∈ tx.deal.signers ∨ ∃ h ∈ a.heard, h.thing.id = tx.deal.once.at_ ∧ h.said.agrees = .deal
  defines : ∀ x ∈ tx.deal.definitions, decides tx.deal a.heard x.issuerPrincipalId = true
  takes : a.settled.takes = a.loaded.takes ++ a.heard.flatMap (·.takes)
  dealt : deal c.effectiveTimeMs a.loaded.rows (tx.deal.wants ++ a.heard.flatMap (·.wants)) a.settled.takes = .ok a.settled.after
  kept : checkKeeps tx.deal.sources (keptBy a.heard) a.loaded.rows a.settled.after a.settled.takes = .ok ()
  supplies : settleSupplies (s.ledgered tx.deal) a.settled.takes = .ok a.settled.supply
  atMs : a.settled.atMs = c.effectiveTimeMs
  nextIs : a.next = commit s tx.deal a.prepared a.loaded a.settled

/-- What the book does, is what these facts say. -/
theorem struck {c : BatchContext} {s : LedgerState} {tx : BookTx} {a : Accepted} (h : strike c s tx = .ok a) : Carried c s tx a := by
  simp only [strike, bind_ok, Except.ok.injEq] at h
  obtain ⟨p, opens, statements, auth, l, reads, heard, asks, x, deals, rfl⟩ := h
  simp only [bookOpens, bind_ok, require_ok, recode_ok, Except.ok.injEq] at opens
  obtain ⟨_, back, id, named, plan, planned, _, home, _, begun, _, window, _, tried, _, fits, _, formed, _, shapes, _, askShapes, _, says, brings, hbrings, _, first, rfl⟩ := opens
  simp only [bookReads, readStage, bind_ok, each_ok, Except.ok.injEq] at reads
  obtain ⟨things, hthings, _, defs, rows, hrows, _, leave, rfl⟩ := reads
  simp only [bookAsks, askStage, bind_ok, each_ok, require_ok, Except.ok.injEq] at asks
  obtain ⟨answers, asked, _, ok, _, once, _, defines, rfl⟩ := asks
  simp only [bookDeals, bind_ok, Except.ok.injEq] at deals
  obtain ⟨after, dealt, _, kept, supply, supplies, rfl⟩ := deals
  have agreed := heard_agrees ok
  rw [← agreed] at ok
  exact ⟨⟨home, fits, formed, shapes, askShapes, rfl, named, planned, hbrings, back, first, says, ⟨begun, window⟩, tried⟩, auth, ⟨hthings, defs, rfl, hrows, leave⟩,
    ⟨answers, asked, ok⟩, once, defines, rfl, dealt, kept, supplies, rfl, rfl⟩

theorem read_ok {s : LedgerState} {d : Deal} {p : Prepared} {a : Loaded}
    (h : readStage s d p = .ok a) : Reads s d p a := by
  simp only [readStage, bind_ok, each_ok, Except.ok.injEq] at h
  obtain ⟨things, hthings, _, defs, rows, hrows, _, leave, rfl⟩ := h
  exact ⟨hthings, defs, rfl, hrows, leave⟩

/-- **Whatever is accepted, the book let through.** -/
theorem carried {c : BatchContext} {s : LedgerState} {e : Entry} {a : Accepted} (h : transition c s e = .accepted a) :
    Carried c s (e.toBookTx a.prepared.ownDigest) a := by
  have st := accepted_stages h
  have f := syntax_ok st.syntaxOk
  have asks := st.askOk
  simp only [askStage, bind_ok, each_ok, require_ok, Except.ok.injEq] at asks
  obtain ⟨answers, asked, _, heard, _, once, _, defines, rfl⟩ := asks
  have settled := st.settleOk
  simp only [settleStage, bind_ok, Except.ok.injEq] at settled
  obtain ⟨after, dealt, _, kept, supply, supplies, _, _, _, _, heq⟩ := settled
  have agreed := heard_agrees heard
  rw [← agreed] at heard
  exact ⟨⟨f.home, f.bounds.1, f.formed, f.shapes, f.asks, rfl, f.named, f.planned, f.brings, f.reads.1, f.first, f.says, f.window, f.tried⟩, st.authenticOk, read_ok st.readOk,
    ⟨answers, asked, heard⟩, once, defines, by rw [← heq], by rw [← heq]; exact dealt, by rw [← heq]; exact kept, by rw [← heq]; exact supplies, by rw [← heq], st.nextIs⟩

/-- **An asset is defined in a name only by who decides**: its issuer signed, or it is a thing that decides about all of the transition. Being asked is not enough. -/
theorem issuer_decides_its_definition {c : BatchContext} {s : LedgerState} {e : Entry} {a : Accepted} (h : transition c s e = .accepted a) :
    ∀ x ∈ e.deal.definitions, x.issuerPrincipalId ∈ e.deal.signers ∨ ∃ t ∈ a.heard, t.thing.id = x.issuerPrincipalId ∧ t.said.agrees = .deal := by
  intro x hx
  have this : decides e.deal a.heard x.issuerPrincipalId = true := (carried h).defines x hx
  simpa [decides] using this

/-- **What a thing says must be left with it is there**, once the takes are through. -/
theorem kept_is_there {c : BatchContext} {s : LedgerState} {e : Entry} {a : Accepted} (h : transition c s e = .accepted a) :
    ∀ x ∈ keptBy a.heard, keptThere e.deal.sources a.loaded.rows a.settled.after a.settled.takes x := fun x hx => by
  have all : checkKeeps e.deal.sources (keptBy a.heard) a.loaded.rows a.settled.after a.settled.takes = .ok () := (carried h).kept
  exact require_ok.mp ((each_ok.mp all) x hx)

/-! ## What the things answered -/

/-- That a take is just what an answer says. -/
def Gives.gives (x : Gives) (g : Go) : Prop := g.row = x.row ∧ g.amount = x.amount ∧ g.laid = x.laid ∧ x.to_ = g.to_.goes
/-- One take that a thing's answer asks for, once it was heard. -/
structure Allows (a : Allowed) (t : Thing) (i : Nat) (x : Gives × Nat) (g : Go) : Prop where
  gives : x.1.gives g
  row : g.row < a.rows.length
  mints : g.mints = mintsOf a.sources g.row
  /-- It is in the thing's name, or in that of an asset it issues. -/
  by_ : match g.mints with
    | none => g.by_ = t.id
    | some y => mayMint a.ledger (· == t.id) y g.by_ = .ok ()
  back : ∀ y, g.to_ = .supply y → g.mints = none ∧ (∀ r ∈ a.rows[g.row]?, r.what = assetOf y.what) ∧ a.uses.how (.supply y.resourceId) = some .write
  place : g.place = laidPlace i x.2 ∧ (g.laid.isSome → x.2 < t.ask.lays)
  /-- Whom it pays, unless it lays a row, the entry named. -/
  pays : ∀ p, g.to_ = .one p → g.laid.isSome ∨ ∃ q ∈ t.ask.pays, (∀ r ∈ a.rows[g.row]?, assetOf q.of_ = r.what) ∧ q.to_.getD t.id = p
theorem hearTake_ok {a : Allowed} {t : Thing} {i : Nat} {x : Gives × Nat} {g : Go} (h : hearTake a t i x = .ok g) : Allows a t i x g := by
  unfold hearTake at h
  split at h
  · cases h
  rename_i row hr
  have small := (List.getElem?_eq_some_iff.mp hr).1
  simp only [bind_ok, require_ok, Except.ok.injEq] at h
  obtain ⟨who, hwho, to_, hto, _, lays, rfl⟩ := h
  have by_ : match mintsOf a.sources x.1.row with
      | none => who = t.id
      | some y => mayMint a.ledger (· == t.id) y who = .ok () := by
    cases hm : mintsOf a.sources x.1.row <;> rw [hm] at hwho <;> simp only [heardBy] at hwho ⊢
    · cases hwho; rfl
    · simp only [bind_ok, Except.ok.injEq] at hwho; obtain ⟨_, may, rfl⟩ := hwho; exact may
  unfold heardTo at hto
  split at hto
  · rename_i id hg
    simp only [bind_ok, require_ok, Except.ok.injEq] at hto
    obtain ⟨_, named, rfl⟩ := hto
    refine ⟨⟨rfl, rfl, rfl, hg⟩, small, rfl, by_, fun _ e => (by cases e), ⟨rfl, lays⟩, fun p e => ?_⟩
    cases e
    rcases named with l | ⟨q, hq, of_, to_⟩
    · exact .inl l
    · exact .inr ⟨q, hq, fun r h => by cases hr.symm.trans h; exact of_, to_⟩
  · rename_i y hg
    simp only [bind_ok, require_ok, Except.ok.injEq] at hto
    obtain ⟨_, ⟨how, no⟩, _, what, rfl⟩ := hto
    refine ⟨⟨rfl, rfl, rfl, hg⟩, small, rfl, by_, fun z e => ?_, ⟨rfl, lays⟩, fun _ e => (by cases e)⟩
    cases e; exact ⟨no, fun r h => by cases hr.symm.trans h; exact what, how⟩
  · cases hto

/-- A thing's whole answer, once it was heard. -/
structure Hears (a : Allowed) (t : Thing) (answer : Word) (i : Nat) (h : Heard) : Prop where
  thing : h.thing = t
  said : answer = h.said
  formed : h.said.formed
  takes : collect (hearTake a t i) (withLaid 0 h.said.gives) = .ok h.takes
  maxGives : checkMaxGives a.rows t.ask.maxGives h.takes = .ok ()
  rests : ∀ who ∈ h.said.relies, ∃ j < i, ∃ g, a.agreed[j]? = some (who, g) ∧ g.covers t.id = true
theorem hearThing_ok {a : Allowed} {x : (Thing × Word) × Nat} {h : Heard} (ok : hearThing a x = .ok h) : Hears a x.1.1 x.1.2 x.2 h := by
  have rests := relies_on_earlier (show hearThing a ((x.1.1, x.1.2), x.2) = .ok h from ok)
  simp only [hearThing, bind_ok, require_ok] at ok
  obtain ⟨_, formed, ts, takes, _, mg, _, _, _, _, heq⟩ := ok
  cases heq
  exact ⟨rfl, rfl, formed, takes, mg, rests⟩

/-- Every thing that is asked answered its question and was heard. -/
theorem ask_ok {c : BatchContext} {s : LedgerState} {tx : BookTx} {a : Accepted} (st : Carried c s tx a) :
    a.heard.length = a.loaded.things.length ∧
    ∀ (i : Nat) (h : Heard), a.heard[i]? = some h → ∃ t answer, a.loaded.things[i]? = some t ∧
      putQuestion c.answers (told c tx.deal a.prepared a.statements a.loaded) t = .ok answer ∧ Hears (a.allowed s tx.deal) t answer i h := by
  obtain ⟨answers, asked, heard⟩ := st.heard
  have len := collect_length asked
  have len' := collect_length heard
  simp only [List.length_zipIdx, List.length_zip, len, Nat.min_self] at len'
  refine ⟨len', fun i h hi => ?_⟩
  have at_ : i < a.loaded.things.length := len' ▸ (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨answer, ha, put_⟩ := collect_get asked (List.getElem?_eq_getElem at_)
  have hz : (a.loaded.things.zip answers).zipIdx[i]? = some ((a.loaded.things[i], answer), i) := by
    simp only [List.getElem?_zipIdx, Nat.zero_add]
    rw [show (a.loaded.things.zip answers)[i]? = some (a.loaded.things[i], answer) from List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem at_, ha⟩]; rfl
  obtain ⟨h', hh, ok⟩ := collect_get heard hz
  cases hi.symm.trans hh
  exact ⟨_, answer, List.getElem?_eq_getElem at_, put_, hearThing_ok ok⟩

/-- **Nobody rests on somebody who rests on them:** whoever an accepted deal's word relies on was asked before it and agreed, so every chain of reliance comes to an end
at a word that relies on nobody. -/
theorem no_circle {c : BatchContext} {s : LedgerState} {e : Entry} {a : Accepted} (h : transition c s e = .accepted a) :
    ∀ (i : Nat) (x : Heard), a.heard[i]? = some x → ∀ who ∈ x.said.relies, ∃ j < i, ∃ y, a.heard[j]? = some y ∧ y.thing.id = who ∧ y.said.agrees.covers x.thing.id = true := by
  intro i x hx who hw
  obtain ⟨t, answer, _, _, hears⟩ := (ask_ok (carried h)).2 i x hx
  obtain ⟨j, lt, g, at_, covers⟩ := hears.rests who hw
  simp only [Accepted.allowed, List.getElem?_map, Option.map_eq_some_iff] at at_
  obtain ⟨y, hy, is⟩ := at_
  simp only [Heard.agrees, Prod.mk.injEq] at is
  exact ⟨j, lt, y, hy, is.1, by rw [is.2, hears.thing]; exact covers⟩

/-- Whatever a thing takes, its answer said so. -/
theorem heard_take {c : BatchContext} {s : LedgerState} {tx : BookTx} {a : Accepted} (st : Carried c s tx a) {g : Go} (hg : g ∈ a.heard.flatMap (·.takes)) :
    ∃ (i : Nat) (h : Heard) (x : Gives × Nat), a.heard[i]? = some h ∧ a.loaded.things[i]? = some h.thing ∧ x.1 ∈ h.said.gives ∧ h.said.formed ∧ Allows (a.allowed s tx.deal) h.thing i x g := by
  obtain ⟨h, hh, hg⟩ := List.mem_flatMap.mp hg
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hh
  obtain ⟨t, answer, ht, _, hears⟩ := (ask_ok st).2 i h hi
  obtain ⟨x, hx, ok⟩ := collect_mem hears.takes hg
  have inside : ∀ {ts : List Gives} {n : Nat}, x ∈ withLaid n ts → x.1 ∈ ts := by
    intro ts
    induction ts with
    | nil => intro n h; cases h
    | cons u ts ih =>
      intro n h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
  exact ⟨i, h, x, hi, hears.thing ▸ ht, inside hx, hears.formed, hears.thing ▸ hearTake_ok ok⟩

/-! ### Every row that is laid has a number of its own -/

/-- The most single-lane rows that one transition may lay. -/
def maxLaid : Nat := maxTakes + maxOfAsk * maxAsks
/-- Total candidate row ID slots (single-lane + multi-lane signer rows). -/
def maxAllLaid : Nat := maxLaid + maxTakes * maxLanes
/-- Unified candidate row ID map covering both `rowId` and `laneRowId`. -/
def candidateRowId (tx : Digest32) (idx : Nat) : Digest32 :=
  if idx < maxLaid then rowId tx idx
  else laneRowId tx ((idx - maxLaid) / maxLanes) ((idx - maxLaid) % maxLanes)
/-- Candidate slot indices `< maxAllLaid` for every row a take `t` can lay. -/
def laidPlaces (t : Go) : List Nat :=
  match t.laid with
  | none => []
  | some l => match l.lanes with
    | none => [t.place]
    | some k => if k = 0 then [t.place] else (List.range k).map fun lane => maxLaid + t.place * maxLanes + lane

private theorem laidPlaces_ids {tx : Digest32} {t : Go} (hplace : t.laid.isSome → t.place < maxLaid)
    (hlanes : ∀ l ∈ t.laid, ∀ k ∈ l.lanes, t.place < maxTakes ∧ k ≤ maxLanes) :
    (laidPlaces t).map (candidateRowId tx) = laidIds tx t := by
  unfold laidPlaces laidIds
  cases hl : t.laid with
  | none => rfl
  | some l =>
    cases hk : l.lanes with
    | none => simp [hk, candidateRowId, hplace (by simp [hl])]
    | some k =>
      by_cases hz : k = 0
      · simp [hk, hz, candidateRowId, hplace (by simp [hl])]
      · simp only [hk, hz, ↓reduceIte, List.map_map]
        refine List.map_congr_left fun lane hlane => ?_
        have hlt : lane < k := List.mem_range.mp hlane
        have hkl := (hlanes l hl k hk).2
        have hln : lane < maxLanes := Nat.lt_of_lt_of_le hlt hkl
        simp only [Function.comp_def, candidateRowId]
        have hge : ¬ (maxLaid + t.place * maxLanes + lane < maxLaid) := by omega
        rw [ite_eq_right hge]
        have hdiv : (maxLaid + t.place * maxLanes + lane - maxLaid) / maxLanes = t.place := by unfold maxLanes at *; omega
        have hmod : (maxLaid + t.place * maxLanes + lane - maxLaid) % maxLanes = lane := by unfold maxLanes at *; omega
        rw [hdiv, hmod]

theorem places_of {a : Allowed} {t : Thing} {i : Nat} (lays : t.ask.lays ≤ maxOfAsk) : ∀ {gives : List Gives} {n : Nat} {gs : List Go}, collect (hearTake a t i) (withLaid n gives) = .ok gs →
    ((gs.filter (·.laid.isSome)).map (·.place)).Pairwise (· < ·) ∧ ∀ g ∈ gs, g.laid.isSome → laidPlace i n ≤ g.place ∧ g.place < laidPlace (i + 1) 0
  | [], n, gs, h => by simp only [withLaid, collect, Except.ok.injEq] at h; subst h; simp
  | x :: gives, n, gs, h => by
    simp only [withLaid, collect, bind_ok, Except.ok.injEq] at h
    obtain ⟨g, hg, rest, hrest, rfl⟩ := h
    have one := hearTake_ok hg
    obtain ⟨sorted, bounds⟩ := places_of lays hrest
    have laid := one.gives.2.2.1
    simp only at laid
    cases hl : x.laid with
    | none =>
      rw [hl] at laid
      simp only [hl, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at bounds
      rw [List.filter_cons_of_neg (by simp [laid])]
      refine ⟨sorted, fun g' hg' l => ?_⟩
      rcases List.mem_cons.mp hg' with rfl | h
      · simp [laid] at l
      · exact bounds g' h l
    | some l =>
      rw [hl] at laid
      have small := one.place.2 (by simp [laid])
      have at_ := one.place.1
      simp only [hl, Option.isSome_some, ↓reduceIte] at bounds
      simp only [laidPlace] at at_ bounds ⊢
      simp only at small at_
      have small : n < maxOfAsk := Nat.lt_of_lt_of_le small lays
      rw [List.filter_cons_of_pos (by simp [laid]), List.map_cons, List.pairwise_cons]
      refine ⟨⟨fun p hp => ?_, sorted⟩, fun g' hg' l => ?_⟩
      · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hp
        obtain ⟨mem, l⟩ := List.mem_filter.mp hg'
        have := bounds g' mem l; omega
      · rcases List.mem_cons.mp hg' with rfl | h
        · rw [Nat.mul_add]; omega
        · have := bounds g' h l; omega

theorem laid_apart {c : BatchContext} {s : LedgerState} {tx : BookTx} {a : Accepted} (st : Carried c s tx a) :
    let ts := a.loaded.takes ++ a.heard.flatMap (·.takes)
    (ts.flatMap laidPlaces).Nodup ∧ (∀ p ∈ ts.flatMap laidPlaces, p < maxAllLaid) ∧
    ∀ g ∈ ts, (laidPlaces g).map (candidateRowId a.prepared.id) = laidIds a.prepared.id g := by
  have formed := st.opened
  have reads := st.reads
  have few : tx.deal.takes.length ≤ maxTakes := formed.fits.2.2.2.2.1
  have rshapes := formed.shapes
  simp only [checkRowShapes, require_ok] at rshapes
  have tshapes := rshapes.2.1
  have shapes := formed.asks
  simp only [checkAskShapes, require_ok] at shapes
  obtain ⟨shape, _⟩ := shapes
  have asks : tx.deal.asks.length ≤ maxAsks := formed.fits.2.2.2.2.2.2
  have brings_len : ∀ {as_ : List Ask} {bs : List ByteArray} {rs : List (Option ByteArray)}, resolveBrings as_ bs = .ok rs → rs.length = as_.length := by
    intro as_
    induction as_ with
    | nil => intro bs rs h; cases bs <;> simp [resolveBrings] at h; subst h; rfl
    | cons a as_ ih =>
      intro bs rs h
      unfold resolveBrings at h
      split at h
      · simp only [Except.map] at h
        cases h' : resolveBrings as_ bs with
        | error e => rw [h'] at h; cases h
        | ok rest => rw [h'] at h; cases h; simp [ih h']
      · cases bs with
        | nil => cases h
        | cons b rest =>
          simp only [bind_ok, require_ok] at h
          obtain ⟨_, _, h⟩ := h
          cases h' : resolveBrings as_ rest with
          | error e => simp [h', Except.map] at h
          | ok out => simp [h', Except.map] at h; subst h; simp [ih h']
  have things := collect_length reads.things
  rw [List.length_zipIdx, List.length_zip, brings_len formed.brings, Nat.min_self] at things
  have first : ∀ g ∈ a.loaded.takes, g.place < maxTakes ∧ ∀ l ∈ g.laid, ∀ k ∈ l.lanes, minLanes ≤ k ∧ k ≤ maxLanes := by
    intro g hg
    rw [reads.takes] at hg
    obtain ⟨⟨t, i⟩, hi, rfl⟩ := List.mem_map.mp hg
    have hget := List.mk_mem_zipIdx_iff_getElem?.mp hi
    have hlt := (List.getElem?_eq_some_iff.mp hget).1
    refine ⟨Nat.lt_of_lt_of_le hlt few, fun l hl k hk => ?_⟩
    simp only [RowTake.go, Option.mem_def, Option.map_eq_some_iff] at hl
    obtain ⟨l0, hl0, rfl⟩ := hl
    have hts := (tshapes t (List.mem_of_getElem? hget)).2.2.2.2 l0 hl0
    exact hts.2.2.1 k hk
  have sorted0 : (a.loaded.takes.map (·.place)).Pairwise (· < ·) := by
    have : a.loaded.takes.map (·.place) = List.range tx.deal.takes.length := by
      rw [reads.takes, Deal.gos, List.map_map, List.range_eq_range', ← List.zipIdx_map_snd 0 tx.deal.takes]; rfl
    rw [this]; exact List.pairwise_lt_range
  have signer_bounds : ∀ g ∈ a.loaded.takes, ∀ p ∈ laidPlaces g,
      (p = g.place ∧ p < maxTakes) ∨ (maxLaid + g.place * maxLanes ≤ p ∧ p < maxLaid + (g.place + 1) * maxLanes ∧ p < maxAllLaid) := by
    intro g hg p hp
    have ⟨hgp, hgl⟩ := first g hg
    unfold laidPlaces at hp
    cases hl : g.laid with
    | none => simp [hl] at hp
    | some l =>
      simp only [hl] at hp
      cases hk : l.lanes with
      | none => simp only [hk, List.mem_singleton] at hp; exact .inl ⟨hp, hp ▸ hgp⟩
      | some k =>
        simp only [hk] at hp
        have ⟨hlo, hhi⟩ := hgl l hl k hk
        have hnz : k ≠ 0 := by unfold minLanes at hlo; omega
        simp only [hnz, ↓reduceIte, List.mem_map] at hp
        obtain ⟨lane, hlane, rfl⟩ := hp
        have hlt : lane < k := List.mem_range.mp hlane
        have hmul : (g.place + 1) * maxLanes ≤ maxTakes * maxLanes := Nat.mul_le_mul_right maxLanes (Nat.succ_le_of_lt hgp)
        refine .inr ⟨by omega, ?_, ?_⟩
        · rw [Nat.add_mul, Nat.one_mul]; omega
        · unfold maxAllLaid; rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have signer_nodup_each : ∀ g ∈ a.loaded.takes, (laidPlaces g).Nodup := by
    intro g _
    unfold laidPlaces
    cases hl : g.laid with
    | none => simp
    | some l =>
      cases hk : l.lanes with
      | none => simp [hk]
      | some k =>
        by_cases hz : k = 0
        · simp [hk, hz]
        · simp only [hk, hz, ↓reduceIte]
          rw [List.Nodup, List.pairwise_map]
          exact List.pairwise_lt_range.imp fun h => by omega
  have signer_nodup_aux : ∀ (xs : List Go), (xs.map (·.place)).Pairwise (· < ·) →
      (∀ g ∈ xs, (laidPlaces g).Nodup) →
      (∀ g ∈ xs, ∀ p ∈ laidPlaces g, (p = g.place ∧ p < maxTakes) ∨ (maxLaid + g.place * maxLanes ≤ p ∧ p < maxLaid + (g.place + 1) * maxLanes ∧ p < maxAllLaid)) →
      (xs.flatMap laidPlaces).Nodup := by
    intro xs
    induction xs with
    | nil => intro _ _ _; simp
    | cons g gs ih =>
      intro hpw hnd hbd
      rw [List.map_cons, List.pairwise_cons] at hpw
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨hnd g List.mem_cons_self,
        ih hpw.2 (fun u hu => hnd u (List.mem_cons_of_mem _ hu)) (fun u hu => hbd u (List.mem_cons_of_mem _ hu)),
        fun x hx y hy e => ?_⟩
      subst e
      obtain ⟨g', hg', hy'⟩ := List.mem_flatMap.mp hy
      have hlt : g.place < g'.place := hpw.1 g'.place (List.mem_map_of_mem hg')
      have h1 := hbd g List.mem_cons_self x hx
      have h2 := hbd g' (List.mem_cons_of_mem _ hg') x hy'
      rcases h1 with ⟨rfl, _⟩ | ⟨_, _, _⟩ <;> rcases h2 with ⟨e2, _⟩ | ⟨_, _, _⟩ <;> unfold maxLaid maxTakes maxOfAsk maxAsks maxLanes at * <;> omega
  have signer_nodup : (a.loaded.takes.flatMap laidPlaces).Nodup := signer_nodup_aux a.loaded.takes sorted0 signer_nodup_each signer_bounds
  -- The answers in their order, each with a stretch of its own; contract takes never split into lanes (`givesShape`).
  have all : ∀ (hs : List Heard) (k : Nat), (∀ i h, hs[i]? = some h → ∃ t, t.ask.lays ≤ maxOfAsk ∧ collect (hearTake (a.allowed s tx.deal) t (k + i)) (withLaid 0 h.said.gives) = .ok h.takes) →
      (((hs.flatMap (·.takes)).filter (·.laid.isSome)).map (·.place)).Pairwise (· < ·) ∧
      ∀ g ∈ hs.flatMap (·.takes), g.laid.isSome → laidPlace k 0 ≤ g.place ∧ g.place < laidPlace (k + hs.length) 0 := by
    intro hs
    induction hs with
    | nil => intro k _; simp
    | cons h hs ih =>
      intro k each_
      obtain ⟨t, lays, ok⟩ := each_ 0 h rfl
      obtain ⟨s1, b1⟩ := places_of lays ok
      obtain ⟨s2, b2⟩ := ih (k + 1) fun i h' hi => by
        have := each_ (i + 1) h' (by simpa using hi)
        rwa [show k + (i + 1) = k + 1 + i by omega] at this
      simp only [laidPlace, Nat.add_zero, Nat.mul_add] at b1 b2 ⊢
      rw [List.flatMap_cons, List.filter_append, List.map_append]
      refine ⟨List.pairwise_append.mpr ⟨s1, s2, fun x hx y hy => ?_⟩, fun g hg l => ?_⟩
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hy
        obtain ⟨m, l⟩ := List.mem_filter.mp hg
        obtain ⟨m', l'⟩ := List.mem_filter.mp hg'
        have := b1 g m l; have := b2 g' m' l'; omega
      · simp only [List.length_cons, Nat.mul_add]
        rcases List.mem_append.mp hg with m | m
        · have := b1 g m l; have : 0 ≤ maxOfAsk * hs.length := Nat.zero_le _; omega
        · have := b2 g m l; omega
  obtain ⟨len, each_⟩ := ask_ok st
  obtain ⟨sorted, bounds⟩ := all a.heard 0 fun i h hi => by
    obtain ⟨t, _, ht, _, hears⟩ := each_ i h hi
    refine ⟨t, ?_, by rw [Nat.zero_add]; exact hears.takes⟩
    obtain ⟨x, hx, ok⟩ := collect_mem reads.things (List.mem_of_getElem? ht)
    simp only [readThing, Except.ok.injEq] at ok
    subst ok
    have hmem : x.1 ∈ tx.deal.asks.zip a.prepared.brings := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hx)
    exact (shape _ (List.of_mem_zip hmem).1).2.1
  simp only [laidPlace, Nat.add_zero, Nat.zero_add, Nat.mul_zero] at bounds
  rw [len, things] at bounds
  have most : maxOfAsk * tx.deal.asks.length ≤ maxOfAsk * maxAsks := Nat.mul_le_mul_left _ asks
  have heard_no_lanes : ∀ g ∈ a.heard.flatMap (·.takes), ∀ l ∈ g.laid, l.lanes = none := by
    intro g hg l hl
    obtain ⟨_, _, x, _, _, hx, ok, al⟩ := heard_take st hg
    have hgs := ok.2.1 x.1 hx
    rw [al.gives.2.2.1] at hl
    exact (hgs.2.2.2 l hl).2.2.1
  have heard_flatMap : ∀ (gs : List Go), (∀ g ∈ gs, ∀ l ∈ g.laid, l.lanes = none) →
      gs.flatMap laidPlaces = (gs.filter (·.laid.isSome)).map (·.place) := by
    intro gs
    induction gs with
    | nil => intro _; simp
    | cons g gs ih =>
      intro hnl
      have ih' := ih fun u hu => hnl u (List.mem_cons_of_mem _ hu)
      rw [List.flatMap_cons, List.filter_cons, ih']
      cases hl : g.laid with
      | none => simp [laidPlaces, hl]
      | some l =>
        have hln := hnl g List.mem_cons_self l hl
        simp [laidPlaces, hl, hln]
  have hflat := heard_flatMap (a.heard.flatMap (·.takes)) heard_no_lanes
  refine ⟨?_, ?_, ?_⟩
  · rw [List.flatMap_append, hflat]
    refine List.nodup_append.mpr ⟨signer_nodup, sorted.imp Nat.ne_of_lt, ?_⟩
    intro x hx y hy e
    subst e
    obtain ⟨g, hg, hx'⟩ := List.mem_flatMap.mp hx
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hy
    obtain ⟨m', l'⟩ := List.mem_filter.mp hg'
    have hb1 := signer_bounds g hg g'.place hx'
    have hb2 := bounds g' m' l'
    rcases hb1 with ⟨_, _⟩ | ⟨_, _, _⟩ <;> unfold maxLaid at * <;> omega
  · intro p hp
    rw [List.flatMap_append, hflat] at hp
    rcases List.mem_append.mp hp with m | m
    · obtain ⟨g, hg, hp'⟩ := List.mem_flatMap.mp m
      rcases signer_bounds g hg p hp' with ⟨_, hlt⟩ | ⟨_, _, hlt⟩
      · unfold maxAllLaid maxLaid; omega
      · exact hlt
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp m
      obtain ⟨mg, lg⟩ := List.mem_filter.mp hg
      have := (bounds g mg lg).2
      unfold maxAllLaid maxLaid; omega
  · intro g hg
    rcases List.mem_append.mp hg with m | m
    · have ⟨hgp, hgl⟩ := first g m
      refine laidPlaces_ids (fun _ => by unfold maxLaid; omega) (fun l hl k hk => ⟨hgp, (hgl l hl k hk).2⟩)
    · refine laidPlaces_ids (fun hl => by have := (bounds g m hl).2; unfold maxLaid; omega) (fun l hl k hk => ?_)
      have := heard_no_lanes g m l hl
      rw [this] at hk; cases hk

/-! ## Marks -/

/-- A mark is there for good once it was left, unless it is one that may go some time. -/
theorem marked_mark (s : LedgerState) (x : Topic × Mark × Marked) (t : Topic) {m : Mark} (kept : m.half = none) :
    (s.mark x).marked t m = if x.1 = t ∧ x.2.1 = m then some x.2.2 else s.marked t m := by
  obtain ⟨t', m', b⟩ := x
  simp only [LedgerState.marked, kept, LedgerState.mark]
  cases h : m'.half with
  | none => simp only [look_put, Prod.mk.injEq]
  | some y =>
    simp only
    rw [ite_eq_right]
    rintro ⟨_, rfl⟩
    rw [h] at kept; cases kept

theorem marked_marks (t : Topic) {m : Mark} (kept : m.half = none) : ∀ (xs : List (Topic × Mark × Marked)) (s : LedgerState),
    ((xs.foldl LedgerState.mark s).marked t m).isSome = true ↔ (∃ b, (t, m, b) ∈ xs) ∨ (s.marked t m).isSome = true
  | [], s => by simp
  | x :: xs, s => by
    rw [List.foldl_cons, marked_marks t kept xs, marked_mark s x t kept]
    obtain ⟨t', m', b⟩ := x
    by_cases h : t' = t ∧ m' = m
    · obtain ⟨rfl, rfl⟩ := h; simp
    · rw [ite_eq_right h]
      constructor
      · rintro (⟨b, hb⟩ | old)
        · exact .inl ⟨b, List.mem_cons_of_mem _ hb⟩
        · exact .inr old
      · rintro (⟨b', hb⟩ | old)
        · rcases List.mem_cons.mp hb with e | hb
          · cases e; exact absurd ⟨rfl, rfl⟩ h
          · exact .inl ⟨b', hb⟩
        · exact .inr old

theorem marked_next {s : LedgerState} {d : Deal} {p : Prepared} {a : Loaded} {x : Settled}
    (t : Topic) {m : Mark} (kept : m.half = none) :
    ((commit s d p a x).marked t m).isSome = true ↔ (∃ y, (t, m, y) ∈ marksOf d p.id x) ∨ (s.marked t m).isSome = true := by
  rw [← marked_marks t kept (marksOf d p.id x) s]
  simp only [LedgerState.marked, kept, commit]

/-! ## What there can be -/

/-- What this ledger can have some of: an asset defined here that is counted, or a unit that was made of a collection defined here. -/
def LedgerState.known (s : LedgerState) (y : SupplyOf) : Prop :=
  (∃ d ∈ s.definitions, d.resourceId = y.resourceId ∧ d.fungible = y.unit.isNone) ∧ ∀ u ∈ y.unit, (s.marked (.supply y.resourceId) (.unit u)).isSome = true

theorem what_wide {ds : List ResourceDescriptor} {y : SupplyOf} (h : ∃ d ∈ ds, d.resourceId = y.resourceId ∧ d.fungible = y.unit.isNone) : assetOf y.what < 2 ^ 256 := by
  have small : ∀ b : ByteArray, b.size ≤ 32 → fromBigEndian b < 2 ^ 256 := fun b h =>
    Nat.lt_of_lt_of_le (fromBigEndian_lt rfl) (Nat.pow_le_pow_right (by omega) h : 256 ^ b.size ≤ 256 ^ 32)
  obtain ⟨d, _, e, _⟩ := h
  unfold SupplyOf.what
  split
  · refine small _ ?_
    rw [← e, ResourceDescriptor.resourceId]
    simp only [prefixedCbor]
    cases encodeLedgerCbor d.encode <;> simp [Except.map, markedId_size, prefixedHash, sha256_size]
  · exact small _ (Nat.le_of_eq ((markedId_size _ _).trans (sha256_size _)))

/-- What lies there of some assets, in accounts and in rows. -/
def LedgerState.held (s : LedgerState) (P : Rows.Asset → Bool) : Nat := inAccounts s.accounts P + inRows s.laid P

/-- An asset's supply record; one never written says nothing was ever made. -/
def LedgerState.supplyRecord (s : LedgerState) (r : ResourceId) : SupplyRecord := (supplyOf s.supply r).getD { resourceId := r }

open Classical in
/-- What counts for an asset: itself, or every unit of it. -/
noncomputable def LedgerState.partOf (s : LedgerState) (r : ResourceId) : Rows.Asset → Bool := fun x => decide (∃ y, s.known y ∧ y.resourceId = r ∧ assetOf y.what = x)
theorem partOf_is {s : LedgerState} {r x} : s.partOf r x = true ↔ ∃ y, s.known y ∧ y.resourceId = r ∧ assetOf y.what = x := by simp [LedgerState.partOf]
def only (x : Rows.Asset) : Rows.Asset → Bool := fun y => y = x

/-- **The ledger's invariant.** -/
structure Good (s : LedgerState) : Prop where
  /-- One row for each account that holds something, and no other. -/
  accounts : Tidy s.accounts
  laid : (s.laid.map Prod.fst).Nodup ∧ ∀ x ∈ s.laid, 0 < x.2.n
  /-- Nothing lies there but of what there can be. -/
  lies : (∀ x ∈ s.accounts, ∃ y, s.known y ∧ assetOf y.what = assetOf x.1.2) ∧ ∀ x ∈ s.laid, ∃ y, s.known y ∧ assetOf y.what = x.2.what
  /-- Of a unit there is never more than one. -/
  units : ∀ y, s.known y → y.unit.isSome → s.held (only (assetOf y.what)) ≤ 1
  /-- What circulates is what was made and not destroyed, and is what lies in accounts and rows. -/
  supply : ∀ r, (s.supplyRecord r).totalBurned + (s.supplyRecord r).circulating = (s.supplyRecord r).totalMinted ∧
    (s.supplyRecord r).circulating < maxCirculating ∧ (s.supplyRecord r).circulating = s.held (s.partOf r)

theorem held_congr {s : LedgerState} (lies : (∀ x ∈ s.accounts, ∃ y, s.known y ∧ assetOf y.what = assetOf x.1.2) ∧ ∀ x ∈ s.laid, ∃ y, s.known y ∧ assetOf y.what = x.2.what)
    {P Q : Rows.Asset → Bool} (same : ∀ y, s.known y → P (assetOf y.what) = Q (assetOf y.what)) : s.held P = s.held Q := by
  unfold LedgerState.held inAccounts inRows
  congr 1
  · refine sum_congr fun x hx => ?_
    obtain ⟨y, hy, e⟩ := lies.1 x hx
    rw [← e, same y hy]
  · refine sum_congr fun x hx => ?_
    obtain ⟨y, hy, e⟩ := lies.2 x hx
    rw [← e, same y hy]
theorem held_none {s : LedgerState} (lies : (∀ x ∈ s.accounts, ∃ y, s.known y ∧ assetOf y.what = assetOf x.1.2) ∧ ∀ x ∈ s.laid, ∃ y, s.known y ∧ assetOf y.what = x.2.what)
    {P : Rows.Asset → Bool} (no : ∀ y, s.known y → P (assetOf y.what) = false) : s.held P = 0 := by
  rw [held_congr lies (Q := fun _ => false) no]
  simp only [LedgerState.held, inAccounts, inRows]
  rw [sum_zero fun _ _ => by simp, sum_zero fun _ _ => by simp]

/-! ## What one transition does -/

/-- That different things have different names. Each is a hash of what makes the thing the one it is, so two with one name are a
    collision of SHA-256. -/
structure NoCollision (s : LedgerState) (tx : BookTx) (a : Accepted) : Prop where
  /-- The rows it can lay (single-lane and multi-lane), among themselves and beside those there are. -/
  rows : (∀ i j, i < maxAllLaid → j < maxAllLaid → candidateRowId a.prepared.id i = candidateRowId a.prepared.id j → i = j) ∧
    ∀ i < maxAllLaid, candidateRowId a.prepared.id i ∉ s.laid.map Prod.fst
  /-- Assets and units: all that there can be here, and what the transition destroys. -/
  assets : ∀ x y, (a.next.known x ∨ ∃ t ∈ a.settled.takes, t.to_ = .supply x) → (a.next.known y ∨ ∃ t ∈ a.settled.takes, t.to_ = .supply y) → assetOf x.what = assetOf y.what → x = y

/-- What the stages let through, as far as it is about rows: of the signers and of the things alike. -/
structure Deals (s : LedgerState) (tx : BookTx) (a : Accepted) (l : Ledgered) (ts : List Go) (ms : Nat) : Prop where
  takes : ts = a.settled.takes
  ledgered : l = s.ledgered tx.deal
  rests : Rests l s.accounts s.laid tx.deal.sources a.loaded.rows ts
  dealt : ∃ wants, deal ms a.loaded.rows wants ts = .ok a.settled.after
  supplies : settleSupplies l ts = .ok a.settled.supply
  accounts : a.next.accounts = settleAccounts s.accounts tx.deal.sources a.loaded.rows ts
  laid : a.next.laid = settleRows ms s.laid tx.deal.sources ts a.prepared.id a.settled.after
  definitions : a.next.definitions = tx.deal.definitions ++ s.definitions
  written : a.next.supply = a.settled.supply ++ s.supply.filter fun r => r.resourceId ∉ a.settled.supply.map (·.resourceId)
  marks : ∀ t m, m.half = none → ((a.next.marked t m).isSome = true ↔ (∃ y, (t, m, y) ∈ marksOf tx.deal a.prepared.id a.settled) ∨ (s.marked t m).isSome = true)
  places : (ts.flatMap laidPlaces).Nodup ∧ (∀ p ∈ ts.flatMap laidPlaces, p < maxAllLaid) ∧
    ∀ g ∈ ts, (laidPlaces g).map (candidateRowId a.prepared.id) = laidIds a.prepared.id g

theorem carried_deals {c : BatchContext} {s : LedgerState} {tx : BookTx} {a : Accepted} (h : Carried c s tx a) :
    Deals s tx a (s.ledgered tx.deal) a.settled.takes c.effectiveTimeMs := by
  have st := h
  have formed := st.opened
  have reads := st.reads
  have e0 := st.takes
  have e3 := st.atMs
  have shapes := formed.shapes
  simp only [checkRowShapes, require_ok] at shapes
  obtain ⟨once, shape, _⟩ := shapes
  obtain ⟨length, row, back⟩ := loadRows_ok reads.rows
  have each_ : ∀ g ∈ a.settled.takes, g.row < a.loaded.rows.length ∧ 0 < g.amount.val ∧ g.mints = mintsOf tx.deal.sources g.row ∧
      ∀ y, g.to_ = .supply y → g.laid = none ∧ g.mints = none ∧ ∀ r ∈ a.loaded.rows[g.row]?, r.what = assetOf y.what := by
    intro g hg
    rw [e0] at hg
    rcases List.mem_append.mp hg with hg | hg
    · have returned := back g hg
      rw [reads.takes] at hg
      obtain ⟨⟨t, i⟩, hi, rfl⟩ := List.mem_map.mp hg
      obtain ⟨pos, _, small, to_, _⟩ := shape t (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hi))
      refine ⟨length ▸ small, pos, rfl, fun y e => ?_⟩
      cases h : t.to_ with
      | supply z =>
        simp only [goesWell, h] at to_
        simp only [checkReturn, e, bind_ok, require_ok] at returned
        exact ⟨by simp [RowTake.go, to_.1], to_.2.1, returned.choose_spec.2⟩
      | _ => simp [RowTake.go, h] at e
    · obtain ⟨i, h, x, hi, _, hx, ok, al⟩ := heard_take st hg
      obtain ⟨pos, _, back, _⟩ := ok.2.1 x.1 hx
      refine ⟨al.row, al.gives.2.1 ▸ pos, al.mints, fun y e => ?_⟩
      rw [al.gives.2.2.2, e] at back
      obtain ⟨no, what, _⟩ := al.back y e
      exact ⟨al.gives.2.2.1.trans back.1, no, what⟩
  refine ⟨rfl, rfl, ⟨once, length, row, fun g hg => (each_ g hg).1, fun g hg => (each_ g hg).2.1, fun g hg => (each_ g hg).2.2.1, fun g hg => (each_ g hg).2.2.2⟩,
    ⟨_, st.dealt⟩, st.supplies, ?_, ?_, ?_, ?_, fun t m kept => ?_, e0 ▸ laid_apart st⟩
  · rw [st.nextIs]; rfl
  · rw [st.nextIs, ← e3]; rfl
  · rw [st.nextIs]; rfl
  · rw [st.nextIs]; rfl
  · rw [st.nextIs]; exact marked_next t kept

/-- What was known stays known. -/
theorem known_next {s : LedgerState} {tx : BookTx} {a : Accepted} {l ts ms} (d : Deals s tx a l ts ms) {y : SupplyOf} (h : s.known y) : a.next.known y := by
  obtain ⟨⟨x, hx, e⟩, marked⟩ := h
  exact ⟨⟨x, by rw [d.definitions]; exact List.mem_append_right _ hx, e⟩, fun u hu => (d.marks _ _ rfl).mpr (.inr (marked u hu))⟩

/-- A supply that a take goes to or comes from is of an asset defined here, and of the right kind. -/
theorem supply_defined {s : LedgerState} {tx : BookTx} {a : Accepted} {l ts ms} (d : Deals s tx a l ts ms) {y : SupplyOf} {r : ResourceDescriptor}
    (h : checkSupply l.definitions y = .ok r) : ∃ x ∈ a.next.definitions, x.resourceId = y.resourceId ∧ x.fungible = y.unit.isNone := by
  rw [d.ledgered] at h
  unfold checkSupply at h
  split at h
  · cases h
  · rename_i x hx
    simp only [bind_ok, require_ok] at h
    obtain ⟨_, kind, _⟩ := h
    rw [d.definitions]
    have : (tx.deal.definitions ++ s.definitions).find? (fun d => d.resourceId = y.resourceId) = some x := by
      exact hx
    refine ⟨x, List.mem_of_find?_eq_some this, by simpa using List.find?_some this, ?_⟩
    cases hu : y.unit <;> cases hf : x.fungible <;> simp [hu, hf] at kind ⊢

/-- **Whatever is taken is of something there can be**: it lay there, or is made now. -/
theorem taken_known {s : LedgerState} {tx : BookTx} {a : Accepted} {l ts ms} (good : Good s) (d : Deals s tx a l ts ms) {t : Go} (ht : t ∈ ts) :
    ∃ r, a.loaded.rows[t.row]? = some r ∧ ∃ y, a.next.known y ∧ assetOf y.what = r.what ∧ ∀ z ∈ t.mints, z = y := by
  obtain ⟨_, dealt⟩ := d.dealt
  have here := d.rests.small t ht
  have pos := d.rests.pos t ht
  have most := (dealt_is d.rests.small dealt).2
  have at_ : t.row < tx.deal.sources.length := d.rests.length ▸ here
  obtain ⟨r, hr, load⟩ := d.rests.row (List.getElem?_eq_getElem at_)
  have full : 0 < r.n := Nat.lt_of_lt_of_le pos (Nat.le_trans (taken_le t ht) (most _ r hr))
  have mints := d.rests.mints t ht
  rw [mintsOf, List.getElem?_eq_getElem at_] at mints
  refine ⟨r, hr, ?_⟩
  cases hs : tx.deal.sources[t.row] with
  | balance k =>
    rw [hs] at load mints
    simp only [loadRow, Except.ok.injEq] at load
    subst load
    have : ∃ x ∈ s.accounts, x.1 = k := by
      refine Classical.byContradiction fun no => ?_
      rw [balance_absent fun h => no (by obtain ⟨x, hx, e⟩ := List.mem_map.mp h; exact ⟨x, hx, e⟩)] at full
      exact absurd full (Nat.lt_irrefl 0)
    obtain ⟨x, hx, rfl⟩ := this
    obtain ⟨y, hy, e⟩ := good.lies.1 x hx
    exact ⟨y, known_next d hy, e, by simp [mints, RowSource.supply?]⟩
  | row id =>
    rw [hs] at load mints
    simp only [loadRow] at load
    split at load
    · rename_i q e
      simp only [Except.ok.injEq] at load
      subst load
      obtain ⟨y, hy, e⟩ := good.lies.2 _ (lookup_mem e)
      exact ⟨y, known_next d hy, e, by simp [mints, RowSource.supply?]⟩
    · cases load
  | supply y =>
    rw [hs] at load mints
    simp only [Option.bind_some, RowSource.supply?] at mints
    refine ⟨y, ⟨?_, fun u hu => ?_⟩, ?_, by simp [mints]⟩
    · simp only [loadRow, unmade, bind_ok] at load
      obtain ⟨x, hx, _⟩ := load
      exact supply_defined d hx
    · refine (d.marks _ _ rfl).mpr (.inl ⟨{ txId := a.prepared.id }, ?_⟩)
      simp only [marksOf, List.mem_append]
      refine .inl (List.mem_map.mpr ⟨(y.resourceId, u), ?_, rfl⟩)
      rw [← d.takes]
      refine List.mem_filterMap.mpr ⟨t, ht, ?_⟩
      rw [mints]; simp [show y.unit = some u from hu]
    · obtain ⟨n, rfl⟩ := unmade_ok load; rfl

theorem taken_wide {s : LedgerState} {tx : BookTx} {a : Accepted} {l ts ms} (good : Good s) (d : Deals s tx a l ts ms) :
    ∀ t ∈ ts, ∀ r ∈ a.loaded.rows[t.row]?, r.what < 2 ^ 256 := by
  intro t ht r hr
  obtain ⟨r', hr', y, hy, e, _⟩ := taken_known good d ht
  cases hr.symm.trans hr'
  rw [← e]; exact what_wide hy.1

/-- **Conservation of the state.** Of any assets, what lies there after an accepted transition, with what it destroyed, is what lay
    there before with what it made. -/
theorem state_conservation {s : LedgerState} {tx : BookTx} {a : Accepted} {l ts ms} (good : Good s) (d : Deals s tx a l ts ms) (P : Rows.Asset → Bool) :
    a.next.held P + burnedOf P ts = s.held P + mintedOf P ts := by
  obtain ⟨_, dealt⟩ := d.dealt
  have := deal_books (tx := a.prepared.id) good.accounts good.laid.1 (taken_wide good d) d.rests dealt P
  rw [LedgerState.held, d.accounts, d.laid]
  exact this

/-! ### Supplies -/

theorem supplyOf_replaced (new old : List SupplyRecord) (r : ResourceId) :
    supplyOf (new ++ old.filter fun x => x.resourceId ∉ new.map (·.resourceId)) r = (supplyOf new r).or (supplyOf old r) := by
  simp only [supplyOf, List.find?_append]
  cases h : new.find? (fun x => x.resourceId = r) with
  | some x => rfl
  | none =>
    simp only [Option.none_or, List.find?_filter]
    refine find_congr fun x _ => ?_
    by_cases hx : x.resourceId = r
    · have : x.resourceId ∉ new.map (·.resourceId) := by
        intro mem
        obtain ⟨y, hy, e⟩ := List.mem_map.mp mem
        have := List.find?_eq_none.mp h y hy
        exact this (by simpa using e.trans hx)
      simp [hx] at this ⊢
      exact this
    · simp [hx]

/-- What a transition writes of a supply: what there was, with what it makes and without what it destroys. -/
theorem settled_supply {l : Ledgered} {ts : List Go} {r : ResourceId} : ∀ {rs : List ResourceId} {xs : List SupplyRecord}, collect (settleSupply l ts) rs = .ok xs →
    (r ∉ rs → supplyOf xs r = none) ∧ (r ∈ rs → ∃ x, supplyOf xs r = some x ∧ settleSupply l ts r = .ok x)
  | [], xs, h => by simp only [collect, Except.ok.injEq] at h; subst h; simp [supplyOf]
  | q :: rs, xs, h => by
    simp only [collect, bind_ok, Except.ok.injEq] at h
    obtain ⟨x, hx, ys, hy, rfl⟩ := h
    have ih := settled_supply (r := r) hy
    have named : x.resourceId = q := by
      simp only [settleSupply, bind_ok, Except.ok.injEq] at hx; obtain ⟨_, _, rfl⟩ := hx; rfl
    by_cases e : q = r
    · subst e
      exact ⟨fun h => absurd List.mem_cons_self h, fun _ => ⟨x, by simp [supplyOf, named], hx⟩⟩
    · have : supplyOf (x :: ys) r = supplyOf ys r := by simp [supplyOf, named, e]
      rw [this]
      exact ⟨fun h => ih.1 fun k => h (List.mem_cons_of_mem _ k), fun h => ih.2 ((List.mem_cons.mp h).resolve_left (Ne.symm e))⟩

theorem supply_next {s : LedgerState} {tx : BookTx} {a : Accepted} {l ts ms} (d : Deals s tx a l ts ms) (r : ResourceId) :
    (r ∉ changedSupplies l ts → a.next.supplyRecord r = s.supplyRecord r) ∧
    (r ∈ changedSupplies l ts → settleSupply l ts r = .ok (a.next.supplyRecord r)) := by
  have := settled_supply (r := r) d.supplies
  constructor
  · intro h; rw [LedgerState.supplyRecord, d.written, supplyOf_replaced, this.1 h]; rfl
  · intro h
    obtain ⟨x, e, hx⟩ := this.2 h
    rw [hx, LedgerState.supplyRecord, d.written, supplyOf_replaced, e]; rfl

/-- What is neither made nor destroyed keeps its supply. -/
theorem unchanged_supply {l : Ledgered} {ts : List Go} {r : ResourceId} (back : ∀ t ∈ ts, ∀ y, t.to_ = .supply y → t.mints = none)
    (h : r ∉ changedSupplies l ts) : madeOf r ts = 0 ∧ destroyedOf r ts = 0 := by
  have no : ∀ t ∈ ts, ∀ x, t.supply = some x → x.resourceId ≠ r := by
    intro t ht x hx e
    refine h ?_
    rw [changedSupplies, List.mem_eraseDups, List.mem_append]
    exact .inr (List.mem_filterMap.mpr ⟨t, ht, by simp [hx, e]⟩)
  constructor
  · refine sum_zero fun t ht => ?_
    cases hm : t.mints with
    | none => simp
    | some x => simp [no t ht x (by simp [Go.supply, hm])]
  · refine sum_zero fun t ht => ?_
    cases hd : t.to_ with
    | one p => rfl
    | supply x => simp [no t ht x (by simp [Go.supply, back t ht x hd, hd])]

/-! ### The step -/

theorem any_mem {α : Type} {o : Option α} {p : α → Bool} (h : o.any p = true) : ∃ x ∈ o, p x = true := by
  cases o with
  | none => simp at h
  | some x => exact ⟨x, rfl, by simpa using h⟩
theorem mem_balance {a : Accounts} (tidy : Tidy a) {x : AccountKey × Nat} (h : x ∈ a) : balanceOf a x.1 = x.2 := by
  have nodup := tidy.1
  clear tidy
  induction a with
  | nil => cases h
  | cons y a ih =>
    simp only [List.map_cons, List.nodup_cons] at nodup
    rw [balance_cons]
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · rw [ite_eq_right fun e : y.1 = x.1 => nodup.1 (e ▸ List.mem_map_of_mem h), ih h nodup.2]

section step
variable {s : LedgerState} {tx : BookTx} {a : Accepted} {l : Ledgered} {ts : List Go} {ms : Nat}

/-- Every account moves by exactly what is taken out of it and paid into it, and what is taken out was there before. -/
theorem accounts_step (good : Good s) (d : Deals s tx a l ts ms) :
    Tidy a.next.accounts ∧ (∀ k, balanceOf a.next.accounts k + takenOut tx.deal.sources ts k = balanceOf s.accounts k + paidIn a.loaded.rows ts k) ∧
    ∀ k, takenOut tx.deal.sources ts k ≤ balanceOf s.accounts k := by
  obtain ⟨_, dealt⟩ := d.dealt
  have wide := taken_wide good d
  have most := (dealt_is d.rests.small dealt).2
  obtain ⟨tidy, each_, _⟩ := accounts_books good.accounts d.rests wide most (fun _ => false)
  rw [← d.accounts] at tidy each_
  exact ⟨tidy, each_, takenOut_le d.rests most⟩

/-- What lies there afterwards lay there before, of the same asset and no more of it, or was laid just now under an id that none had. -/
theorem laid_next (good : Good s) (d : Deals s tx a l ts ms) (apart : NoCollision s tx a) :
    (a.next.laid.map Prod.fst).Nodup ∧ ∀ x ∈ a.next.laid, 0 < x.2.n ∧ ((∃ q ∈ s.laid, x.1 = q.1 ∧ x.2.what = q.2.what ∧ x.2.n ≤ q.2.n) ∨
      ∃ t ∈ ts, ∃ r, t.laid.isSome ∧ a.loaded.rows[t.row]? = some r ∧ x.2.what = r.what ∧ x.1 ∉ s.laid.map Prod.fst) := by
  obtain ⟨_, dealt⟩ := d.dealt
  have mapFlat : (ts.flatMap laidPlaces).map (candidateRowId a.prepared.id) = ts.flatMap (laidIds a.prepared.id) := by
    rw [List.map_flatMap]
    exact flatMap_congr_mem d.places.2.2
  have newNodup : (ts.flatMap (laidIds a.prepared.id)).Nodup := by
    rw [← mapFlat]
    have hnd := d.places.1
    rw [List.Nodup] at hnd
    rw [List.Nodup, List.pairwise_map]
    exact hnd.imp_of_mem fun hx hy ne e => ne (apart.rows.1 _ _ (d.places.2.1 _ hx) (d.places.2.1 _ hy) e)
  have newApart : ∀ t ∈ ts, ∀ id ∈ laidIds a.prepared.id t, id ∉ s.laid.map Prod.fst := by
    intro t ht id hid
    rw [← d.places.2.2 t ht] at hid
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hid
    exact apart.rows.2 p (d.places.2.1 p (List.mem_flatMap.mpr ⟨t, ht, hp⟩))
  rw [d.laid]
  exact rows_next good.laid.1 good.laid.2 d.rests dealt newNodup newApart

/-- Nothing lies there afterwards but of what there can be. -/
theorem lies_next (good : Good s) (d : Deals s tx a l ts ms) (apart : NoCollision s tx a) :
    Tidy a.next.accounts ∧ ((a.next.laid.map Prod.fst).Nodup ∧ ∀ x ∈ a.next.laid, 0 < x.2.n) ∧
    (∀ x ∈ a.next.accounts, ∃ y, a.next.known y ∧ assetOf y.what = assetOf x.1.2) ∧ ∀ x ∈ a.next.laid, ∃ y, a.next.known y ∧ assetOf y.what = x.2.what := by
  obtain ⟨_, dealt⟩ := d.dealt
  have wide := taken_wide good d
  obtain ⟨tidy, each_, _⟩ := accounts_step good d
  obtain ⟨nodup, lie⟩ := laid_next good d apart
  refine ⟨tidy, ⟨nodup, fun x hx => (lie x hx).1⟩, fun x hx => ?_, fun x hx => ?_⟩
  · have pos := tidy.2 x hx
    rw [← mem_balance tidy hx] at pos
    have := each_ x.1
    by_cases old : balanceOf s.accounts x.1 = 0
    · have : 0 < paidIn a.loaded.rows ts x.1 := by omega
      have : ∃ p ∈ ts.flatMap (·.credits a.loaded.rows), p.1 = x.1 := by
        refine Classical.byContradiction fun no => absurd this (Nat.not_lt.mpr (Nat.le_of_eq (sum_zero fun p hp => ite_eq_right fun e => no ⟨p, hp, e⟩)))
      obtain ⟨p, hp, e⟩ := this
      obtain ⟨t, ht, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨r, hr, y, hy, ey, _⟩ := taken_known good d ht
      refine ⟨y, hy, ?_⟩
      unfold Go.credits at hp
      rw [hr] at hp
      split at hp
      · rename_i h _ _
        cases h
        simp only [List.mem_singleton] at hp
        subst hp
        rw [← e, ey, assetOf, resourceOf, fromBigEndian_bigEndian]
        exact (Nat.mod_eq_of_lt (wide t ht _ hr)).symm
      · cases hp
    · have : ∃ q ∈ s.accounts, q.1 = x.1 := Classical.byContradiction fun no => old (balance_absent fun h => no (by obtain ⟨q, hq, e⟩ := List.mem_map.mp h; exact ⟨q, hq, e⟩))
      obtain ⟨q, hq, e⟩ := this
      obtain ⟨y, hy, ey⟩ := good.lies.1 q hq
      exact ⟨y, known_next d hy, by rw [ey, e]⟩
  · rcases (lie x hx).2 with ⟨q, hq, _, hw, _⟩ | ⟨t, ht, r, _, hr, hw, _⟩
    · obtain ⟨y, hy, ey⟩ := good.lies.2 q hq
      exact ⟨y, known_next d hy, by rw [ey, hw]⟩
    · obtain ⟨r', hr', y, hy, ey, _⟩ := taken_known good d ht
      cases hr.symm.trans hr'
      exact ⟨y, hy, by rw [ey, hw]⟩

/-- What takes make of an asset, counted by what its rows are called or by what it is. -/
theorem minted_is (good : Good s) (d : Deals s tx a l ts ms) (apart : NoCollision s tx a) (r : ResourceId) : mintedOf (a.next.partOf r) ts = madeOf r ts := by
  refine sum_congr fun t ht => ?_
  cases hm : t.mints with
  | none => simp
  | some x =>
    obtain ⟨_, _, y, hy, _, same⟩ := taken_known good d ht
    cases same x hm
    have : a.next.partOf r (assetOf x.what) = decide (x.resourceId = r) := by
      by_cases e : x.resourceId = r
      · rw [partOf_is.mpr ⟨x, hy, e, rfl⟩]; simp [e]
      · rw [decide_eq_false e, Bool.eq_false_iff]
        intro h
        obtain ⟨z, hz, ez, e'⟩ := partOf_is.mp h
        exact e (apart.assets z x (.inl hz) (.inl hy) e' ▸ ez)
    simp [this]

/-- The same for what they destroy: it is there, so it is of something known. -/
theorem burned_known (good : Good s) (d : Deals s tx a l ts ms) (apart : NoCollision s tx a) {t : Go} (ht : t ∈ ts) {x : SupplyOf} (h : t.to_ = .supply x) : a.next.known x := by
  obtain ⟨r, hr, y, hy, e, _⟩ := taken_known good d ht
  exact apart.assets y x (.inl hy) (.inr ⟨t, d.takes ▸ ht, h⟩) (e.trans ((d.rests.back t ht x h).2.2 r hr)) ▸ hy
theorem burned_is (good : Good s) (d : Deals s tx a l ts ms) (apart : NoCollision s tx a) (r : ResourceId) : burnedOf (a.next.partOf r) ts = destroyedOf r ts := by
  refine sum_congr fun t ht => ?_
  cases hm : t.to_ with
  | one p => rfl
  | supply x =>
    have hy := burned_known good d apart ht hm
    have : a.next.partOf r (assetOf x.what) = decide (x.resourceId = r) := by
      by_cases e : x.resourceId = r
      · rw [partOf_is.mpr ⟨x, hy, e, rfl⟩]; simp [e]
      · rw [decide_eq_false e, Bool.eq_false_iff]
        intro h
        obtain ⟨z, hz, ez, e'⟩ := partOf_is.mp h
        exact e (apart.assets z x (.inl hz) (.inl hy) e' ▸ ez)
    simp [this]

/-- Of a unit no more is made than one, and none if it was made before. -/
theorem unit_made (good : Good s) (d : Deals s tx a l ts ms) (apart : NoCollision s tx a) {y : SupplyOf} (hy : a.next.known y) {u : Digest32} (hu : y.unit = some u) :
    mintedOf (only (assetOf y.what)) ts ≤ if (s.marked (.supply y.resourceId) (.unit u)).isSome then 0 else 1 := by
  obtain ⟨_, dealt⟩ := d.dealt
  have most := (dealt_is d.rests.small dealt).2
  have is : ∀ t ∈ ts, ∀ x ∈ t.mints, only (assetOf y.what) (assetOf x.what) = true → tx.deal.sources[t.row]? = some (.supply y) := by
    intro t ht x hx e
    obtain ⟨_, _, z, hz, _, same⟩ := taken_known good d ht
    cases same x hx
    have e := apart.assets x y (.inl hz) (.inl hy) (by simpa [only] using e)
    subst e
    have m := d.rests.mints t ht
    rw [show t.mints = some x from hx, mintsOf] at m
    obtain ⟨src, hs, k⟩ := Option.bind_eq_some_iff.mp m.symm
    cases src <;> simp only [RowSource.supply?, Option.some.injEq, reduceCtorEq] at k
    subst k; exact hs
  by_cases some_ : ∃ t ∈ ts, ∃ x ∈ t.mints, only (assetOf y.what) (assetOf x.what) = true
  · obtain ⟨t, ht, x, hx, e⟩ := some_
    have at_ := is t ht x hx e
    obtain ⟨r, hr, load⟩ := d.rests.row at_
    have : mintedOf (only (assetOf y.what)) ts ≤ takenFrom t.row (ts.map (·.law)) := by
      rw [takenFrom_law]
      have : ∀ us : List Go, (∀ v ∈ us, v ∈ ts) → mintedOf (only (assetOf y.what)) us ≤ (us.map fun v => if v.row = t.row then v.amount.val else 0).sum := by
        intro us
        induction us with
        | nil => intro _; exact Nat.le_refl _
        | cons v us ih =>
          intro all
          have ih := ih fun w hw => all w (List.mem_cons_of_mem _ hw)
          simp only [mintedOf, List.map_cons, List.sum_cons] at ih ⊢
          refine Nat.add_le_add ?_ ih
          split
          · rename_i h
            obtain ⟨z, hz, e⟩ := any_mem h
            have := is v (all v List.mem_cons_self) z hz e
            have := (d.rests.once.getElem?_inj (List.getElem?_eq_some_iff.mp this).1).mp (this.trans at_.symm)
            simp [this]
          · exact Nat.zero_le _
      exact this ts fun _ h => h
    refine Nat.le_trans (Nat.le_trans this (most _ r hr)) ?_
    simp only [loadRow, unmade, bind_ok, Except.ok.injEq, hu] at load
    obtain ⟨_, _, rfl⟩ := load
    simp [Rows.plain, d.ledgered, LedgerState.ledgered]
  · rw [show mintedOf (only (assetOf y.what)) ts = 0 from sum_zero fun t ht => ite_eq_right fun h => some_ (by
      exact ⟨t, ht, any_mem h⟩)]
    exact Nat.zero_le _

/-- **Every accepted transition keeps the invariant**, whatever its programs are. -/
theorem good_next {c : BatchContext} (good : Good s) (h : Carried c s tx a) (apart : NoCollision s tx a) : Good a.next := by
  have d := carried_deals h
  obtain ⟨tidy, laid, lies⟩ := lies_next good d apart
  refine ⟨tidy, laid, lies, fun y hy hu => ?_, fun r => ?_⟩
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hu
    have made := unit_made good d apart hy hu
    have books := state_conservation good d (only (assetOf y.what))
    by_cases old : (s.marked (.supply y.resourceId) (.unit u)).isSome = true
    · rw [ite_eq_left old] at made
      have : s.held (only (assetOf y.what)) ≤ 1 := by
        by_cases k : s.known y
        · exact good.units y k (by simp [hu])
        · rw [held_none good.lies fun z hz => ?_]
          · exact Nat.zero_le _
          · simp only [only, decide_eq_false_iff_not]
            exact fun e => k (apart.assets z y (.inl (known_next d hz)) (.inl hy) e ▸ hz)
      omega
    · rw [ite_eq_right old] at made
      have : s.held (only (assetOf y.what)) = 0 := held_none good.lies fun z hz => by
        simp only [only, decide_eq_false_iff_not]
        exact fun e => old ((apart.assets z y (.inl (known_next d hz)) (.inl hy) e ▸ hz).2 u hu)
      omega
  · have books := state_conservation good d (a.next.partOf r)
    rw [minted_is good d apart, burned_is good d apart] at books
    have same : s.held (a.next.partOf r) = s.held (s.partOf r) := held_congr good.lies fun y hy => by
      rw [Bool.eq_iff_iff, partOf_is, partOf_is]
      constructor
      · rintro ⟨z, hz, ez, e⟩
        have := apart.assets z y (.inl hz) (.inl (known_next d hy)) e
        subst this; exact ⟨z, hy, ez, rfl⟩
      · rintro ⟨z, hz, ez, e⟩; exact ⟨z, known_next d hz, ez, e⟩
    rw [same] at books
    obtain ⟨one, two, three⟩ := good.supply r
    obtain ⟨keeps, moves⟩ := supply_next d r
    by_cases ch : r ∈ changedSupplies (s.ledgered tx.deal) a.settled.takes
    · have := moves ch
      simp only [settleSupply, bind_ok, require_ok, Except.ok.injEq] at this
      obtain ⟨_, ⟨_, _, small, _⟩, e⟩ := this
      rw [← e]
      simp only [Ledgered.current, LedgerState.ledgered, LedgerState.supplyRecord] at small one two three books ⊢
      refine ⟨?_, small, ?_⟩ <;> omega
    · obtain ⟨m0, b0⟩ := unchanged_supply (fun t ht y e => (d.rests.back t ht y e).2.1) ch
      rw [keeps ch]
      refine ⟨one, two, ?_⟩; omega

end step

/-! ## Histories -/

/-- One accepted transition of a history, with the context it was decided in. -/
structure Step where
  context : BatchContext
  tx : BookTx
  did : Accepted

/-- A run of what the book let through, oldest first, each in its own context. What is refused leaves nothing (`refused_unchanged`). -/
inductive BookRun : LedgerState → List Step → LedgerState → Prop
  | nil (s : LedgerState) : BookRun s [] s
  | step {c : BatchContext} {s t : LedgerState} {tx : BookTx} {a : Accepted} {rest : List Step}
      (accepted : Carried c s tx a) (apart : NoCollision s tx a) (more : BookRun a.next rest t) :
      BookRun s (⟨c, tx, a⟩ :: rest) t
/-- The same of accepted transitions: all that a ledger goes through. -/
inductive Run : LedgerState → List Step → LedgerState → Prop
  | nil (s : LedgerState) : Run s [] s
  | step {c : BatchContext} {s t : LedgerState} {e : Entry} {a : Accepted} {rest : List Step}
      (accepted : transition c s e = .accepted a) (apart : NoCollision s (e.toBookTx a.prepared.ownDigest) a) (more : Run a.next rest t) :
      Run s (⟨c, e.toBookTx a.prepared.ownDigest, a⟩ :: rest) t
/-- So whatever holds of every run of the book holds of a ledger, whatever its rules are. -/
theorem Run.book {s t : LedgerState} {txs : List Step} (run : Run s txs t) : BookRun s txs t := by
  induction run with
  | nil => exact .nil _
  | step accepted apart _ ih => exact .step (carried accepted) apart ih

theorem good_run {s t : LedgerState} {txs : List Step} (run : BookRun s txs t) (good : Good s) : Good t := by
  induction run with
  | nil => exact good
  | step accepted apart _ ih => exact ih (good_next good accepted apart)

/-- What a step makes and destroys of some assets. -/
def Step.minted (x : Step) (P : Rows.Asset → Bool) : Nat := mintedOf P x.did.settled.takes
def Step.burned (x : Step) (P : Rows.Asset → Bool) : Nat := burnedOf P x.did.settled.takes

/-- **Conservation over a history.** Of any assets, what lies in accounts and rows after a run, with everything it destroyed, is what
    lay there before with everything it made. -/
theorem run_conservation {s t : LedgerState} {txs : List Step} (run : BookRun s txs t) (good : Good s) (P : Rows.Asset → Bool) :
    t.held P + (txs.map (·.burned P)).sum = s.held P + (txs.map (·.minted P)).sum := by
  induction run with
  | nil => simp
  | step accepted apart _ ih =>
    have one := state_conservation good (carried_deals accepted) P
    have more := ih (good_next good accepted apart)
    simp only [List.map_cons, List.sum_cons, Step.burned, Step.minted] at more ⊢
    omega

/-! ### What happens once -/

/-- **A mark stays.** What happened for good has happened in every later state. -/
theorem marks_stay {s t : LedgerState} {txs : List Step} (run : BookRun s txs t) (p : Topic) {m : Mark} (kept : m.half = none)
    (h : (s.marked p m).isSome = true) : (t.marked p m).isSome = true := by
  induction run with
  | nil => exact h
  | step accepted _ _ ih => exact ih (by rw [accepted.nextIs]; exact (marked_next p kept).mpr (.inr h))

/-- Something that every step of a kind finds undone, and leaves done, no two steps of a run do. -/
theorem once_in_run {s t : LedgerState} {txs : List Step} (run : BookRun s txs t) (does : Step → List (Topic × Mark))
    (kept : ∀ x, ∀ m ∈ does x, m.2.half = none)
    (finds : ∀ {c : BatchContext} {s : LedgerState} {tx a}, Carried c s tx a → (does ⟨c, tx, a⟩).Nodup ∧ ∀ m ∈ does ⟨c, tx, a⟩, (s.marked m.1 m.2).isSome = false)
    (leaves : ∀ {c : BatchContext} {s : LedgerState} {tx a}, Carried c s tx a → ∀ m ∈ does ⟨c, tx, a⟩, ∃ y, (m.1, m.2, y) ∈ marksOf tx.deal a.prepared.id a.settled) :
    (txs.flatMap does).Nodup ∧ ∀ m ∈ txs.flatMap does, (s.marked m.1 m.2).isSome = false := by
  induction run with
  | nil => simp
  | @step c s t tx a rest accepted _ _ ih =>
    have next : ∀ m : Topic × Mark, m.2.half = none → ((a.next.marked m.1 m.2).isSome = true ↔ (∃ y, (m.1, m.2, y) ∈ marksOf tx.deal a.prepared.id a.settled) ∨ (s.marked m.1 m.2).isSome = true) := fun m k => by
      rw [accepted.nextIs]; exact marked_next m.1 k
    obtain ⟨nodup, fresh⟩ := finds accepted
    rw [List.flatMap_cons]
    refine ⟨List.nodup_append.mpr ⟨nodup, ih.1, ?_⟩, fun m hm => ?_⟩
    · intro m hm m' hm' e
      subst e
      have := (next m (kept _ m hm)).mpr (.inl (leaves accepted m hm))
      rw [ih.2 m hm'] at this; cases this
    · rcases List.mem_append.mp hm with h | h
      · exact fresh m h
      · obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp h
        cases e : (s.marked m.1 m.2).isSome with
        | false => rfl
        | true =>
          have := (next m (kept x m hx)).mpr (.inr e)
          rw [ih.2 m h] at this; cases this

/-- **What is for good is carried out once.** Whoever signs it and whatever statements it relies on: what members approved happens at
    most once. What has a time is in `once_until`. -/
theorem carried_out_once {s t : LedgerState} {txs : List Step} (run : BookRun s txs t) :
    ((txs.filter fun x => x.tx.deal.once.until_ = none).map fun x => x.tx.deal.once.mark).Nodup ∧
    ∀ x ∈ txs, x.tx.deal.once.until_ = none → ¬s.done x.tx.deal.once := by
  have := once_in_run run (fun x => if x.tx.deal.once.until_ = none then [x.tx.deal.once.mark] else []) (fun x m hm => ?_) (fun {c s tx a} h => ⟨?_, fun m hm => ?_⟩) (fun {c s tx a} h m hm => ?_)
  · obtain ⟨one, two⟩ := this
    have flat : ∀ xs : List Step, (xs.flatMap fun x => if x.tx.deal.once.until_ = none then [x.tx.deal.once.mark] else []) =
        (xs.filter fun x => x.tx.deal.once.until_ = none).map fun x => x.tx.deal.once.mark := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ih => rw [List.flatMap_cons, ih, List.filter_cons]; split <;> simp_all
    refine ⟨flat txs ▸ one, fun x hx e => ?_⟩
    have := two x.tx.deal.once.mark (List.mem_flatMap.mpr ⟨x, hx, by simp [e]⟩)
    simp [LedgerState.done, this]
  · split at hm
    · rename_i e; cases List.mem_singleton.mp hm; simpa [Once.mark, Mark.half, Once.until_] using e
    · cases hm
  · simp only; split <;> simp
  · split at hm
    · cases List.mem_singleton.mp hm; simpa [LedgerState.done] using (h.opened).first
    · cases hm
  · split at hm
    · cases List.mem_singleton.mp hm; exact ⟨_, by simp only [marksOf, List.mem_append]; exact .inr (List.mem_singleton.mpr rfl)⟩
    · cases hm

/-! ### What has a time

Its mark goes when the next period but one begins (`LedgerState.mark`). By then it is too late to try it, if time never runs back. -/

/-- What a transition leaves of the marks that go some time: only its own is new. -/
theorem timed_next {s : LedgerState} {d : Deal} {p : Prepared} {a : Loaded} {x : Settled} :
    ∃ s' : LedgerState, s'.timed = s.timed ∧ (commit s d p a x).timed = (s'.mark (d.once.mark.1, d.once.mark.2, { txId := p.id })).timed := by
  have keep : ∀ (xs : List (Topic × Mark × Marked)) (s : LedgerState), (∀ x ∈ xs, x.2.1.half = none) → (xs.foldl LedgerState.mark s).timed = s.timed := by
    intro xs
    induction xs with
    | nil => intro s _; rfl
    | cons x xs ih =>
      intro s h
      rw [List.foldl_cons, ih _ fun y hy => h y (List.mem_cons_of_mem _ hy)]
      obtain ⟨t, m, y⟩ := x
      simp only [LedgerState.mark, show m.half = none from h _ List.mem_cons_self]
  let before := (madeUnits x.takes).map (fun (r, u) => (Topic.supply r, Mark.unit u, (⟨p.id⟩ : Marked)))
  refine ⟨before.foldl LedgerState.mark s, keep _ _ ?_, ?_⟩
  · intro x hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
  · simp only [commit]
    rw [show marksOf d p.id x = before ++ [(d.once.mark.1, d.once.mark.2, { txId := p.id })] from rfl, List.foldl_append]
    rfl

/-- No mark is of a period later than the next. -/
def Timely (s : LedgerState) (ms : Nat) : Prop := ∀ k x, look s.timed k = some x → x.period ≤ ms / 60000 / oncePeriod + 1
/-- Time never runs back in a run that begins at `ms`. -/
def Forward : Nat → List Step → Prop
  | _, [] => True
  | ms, x :: xs => ms ≤ x.context.effectiveTimeMs ∧ Forward x.context.effectiveTimeMs xs

theorem timely_next {c : BatchContext} {s : LedgerState} {tx : BookTx} {a : Accepted} {ms : Nat} (h : Carried c s tx a)
    (timely : Timely s ms) (later : ms ≤ c.effectiveTimeMs) : Timely a.next c.effectiveTimeMs := by
  have st := h
  have inTime := (st.opened).inTime
  have grown : ms / 60000 / oncePeriod ≤ c.effectiveTimeMs / 60000 / oncePeriod := Nat.div_le_div_right (Nat.div_le_div_right later)
  intro k x hx
  obtain ⟨s', same, e⟩ := timed_next (s := s) (d := tx.deal) (p := a.prepared) (a := a.loaded) (x := a.settled)
  rw [st.nextIs, e] at hx
  simp only [LedgerState.mark, Once.mark, Mark.half] at hx
  cases u : untilMinute tx.deal.once.id with
  | none =>
    simp only [u, Option.map_none] at hx
    rw [same] at hx
    have := timely k x hx; omega
  | some n =>
    simp only [u, Option.map_some, look_put] at hx
    split at hx
    · cases hx
      have := (inTime n u).2
      show n / oncePeriod ≤ _
      have : n / oncePeriod ≤ (c.effectiveTimeMs / 60000 + oncePeriod) / oncePeriod := Nat.div_le_div_right this
      rwa [Nat.add_div_right _ (by decide)] at this
    · rw [same] at hx
      have := timely k x hx; omega

/-- What was done stays done until it is too late to try it. -/
theorem past_next {o : Once} {n : Nat} (time : o.until_ = some n) {c : BatchContext} {s : LedgerState} {tx : BookTx} {a : Accepted} {ms : Nat}
    (accepted : Carried c s tx a) (timely : Timely s ms) (later : ms ≤ c.effectiveTimeMs) (past : s.done o ∨ n * 60000 < ms) :
    a.next.done o ∨ n * 60000 < c.effectiveTimeMs := by
  have st := accepted
  have formed := st.opened
  rcases past with done_ | late
  · -- Either its own period stands, or another took its place, and then it is too late
    have half : (Once.mark o).2.half = some (decide (n / oncePeriod % 2 = 1), n / oncePeriod) := by
      simp only [Once.mark, Mark.half]; rw [show untilMinute o.id = some n from time]; rfl
    simp only [LedgerState.done, LedgerState.marked, half] at done_ ⊢
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp done_
    obtain ⟨z, hz, hy⟩ := Option.bind_eq_some_iff.mp hy
    split at hy
    · rename_i period
      obtain ⟨s', same, e⟩ := timed_next (s := s) (d := tx.deal) (p := a.prepared) (a := a.loaded) (x := a.settled)
      rw [st.nextIs, e]
      simp only [LedgerState.mark, show tx.deal.once.mark.2.half = (untilMinute tx.deal.once.id).map fun n => (decide (n / oncePeriod % 2 = 1), n / oncePeriod) from rfl]
      cases u : untilMinute tx.deal.once.id with
      | none => simp only [Option.map_none, same, hz, Option.bind_some, period, ↓reduceIte, hy]; exact .inl rfl
      | some m =>
        simp only [Option.map_some, look_put]
        by_cases k : (tx.deal.once.mark.1, decide (m / oncePeriod % 2 = 1)) = (o.mark.1, decide (n / oncePeriod % 2 = 1))
        · rw [ite_eq_left k]
          simp only [Option.bind_some]
          by_cases p : m / oncePeriod = n / oncePeriod
          · left
            rw [ite_eq_left p, k, same, hz]
            simp only [period, p, ↓reduceIte, look_put, hy]
            split <;> rfl
          · right
            have parity := (Prod.mk.inj k).2
            have parity : m / oncePeriod % 2 = n / oncePeriod % 2 := by
              have := decide_eq_decide.mp parity; omega
            have old := timely _ z hz
            have grown : ms / 60000 / oncePeriod ≤ c.effectiveTimeMs / 60000 / oncePeriod := Nat.div_le_div_right (Nat.div_le_div_right later)
            obtain ⟨soon, far⟩ := formed.inTime m u
            have a1 : c.effectiveTimeMs / 60000 ≤ m := by omega
            have a1 : c.effectiveTimeMs / 60000 / oncePeriod ≤ m / oncePeriod := Nat.div_le_div_right a1
            have a2 : m / oncePeriod ≤ (c.effectiveTimeMs / 60000 + oncePeriod) / oncePeriod := Nat.div_le_div_right far
            rw [Nat.add_div_right _ (by decide)] at a2
            have more : n / oncePeriod + 1 ≤ c.effectiveTimeMs / 60000 / oncePeriod := by omega
            have : n < (n / oncePeriod + 1) * oncePeriod := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ n (by decide)
            have : (n / oncePeriod + 1) * oncePeriod ≤ c.effectiveTimeMs / 60000 := (Nat.le_div_iff_mul_le (by decide)).mp more
            show n * 60000 < c.effectiveTimeMs
            omega
        · left
          rw [ite_eq_right k, same, hz]
          simp only [Option.bind_some, period, ↓reduceIte, hy]; rfl
    · cases hy
  · have l : ms ≤ c.effectiveTimeMs := later
    exact .inr (Nat.lt_of_lt_of_le late l)

/-- **What has a time is carried out once**, too: after it was done, no later transition of a run does it again. -/
theorem once_until {o : Once} {n : Nat} (time : o.until_ = some n) {txs : List Step} {s t : LedgerState} {ms : Nat} (run : BookRun s txs t) (timely : Timely s ms)
    (forward : Forward ms txs) (past : s.done o ∨ n * 60000 < ms) : ∀ x ∈ txs, x.tx.deal.once ≠ o := by
  induction run generalizing ms with
  | nil => simp
  | step accepted _ _ ih =>
    obtain ⟨later, forward⟩ := forward
    have formed := accepted.opened
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · intro e
      simp only at e
      rcases past with done_ | late
      · exact formed.first (e ▸ done_)
      · have := (formed.inTime n (e ▸ time)).1
        simp only at later; omega
    exact ih (timely_next accepted timely later) forward (past_next time accepted timely later past) x hx

/-! ## Domains -/

/-- **A transition is for one ledger.** It names the one it is applied to, which keeps its name. -/
theorem transition_stays_home {c : BatchContext} {s : LedgerState} {tx : BookTx} {a : Accepted}
    (h : Carried c s tx a) :
    (tx.deal.logId = s.logId ∧ tx.deal.domainId = s.domainId) ∧ a.next.logId = s.logId ∧ a.next.domainId = s.domainId := by
  have st := h
  have : ∀ (xs : List (Topic × Mark × Marked)) (s : LedgerState), (xs.foldl LedgerState.mark s).logId = s.logId ∧ (xs.foldl LedgerState.mark s).domainId = s.domainId := by
    intro xs
    induction xs with
    | nil => intro s; exact ⟨rfl, rfl⟩
    | cons x xs ih =>
      intro s
      obtain ⟨t, m, b⟩ := x
      have := ih (s.mark (t, m, b))
      rw [List.foldl_cons, this.1, this.2]
      simp only [LedgerState.mark]
      split <;> exact ⟨rfl, rfl⟩
  refine ⟨st.opened.home, ?_⟩
  rw [st.nextIs]
  exact this _ s
/-- **Whoever signs for certain rules is bound by no others** (Spec 12 §6): what names rules is accepted under just these. -/
theorem only_these_rules {c : BatchContext} {s : LedgerState} {e : Entry} {a : Accepted} {r : Digest32}
    (h : transition c s e = .accepted a) (named : e.own.rules = some r) : c.rules = r :=
  ((syntax_ok (accepted_stages h).syntaxOk).only r (by simp [named])).symm

end ChronologLedger
