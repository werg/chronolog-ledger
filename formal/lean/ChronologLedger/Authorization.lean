import ChronologLedger.History
import ChronologLedger.Genesis

/-!
# Who authorizes an accepted transition

Every signer agreed to it: by a signature on its body, or by the one on the entry it came in. Everything that is taken was given up by
whoever it belonged to: they signed, or are a thing whose program, asked about this very transition, answered with that very take. So a balance
falls only by its owner's leave (`balance_falls_by_leave`), nothing is made of an asset but as its descriptor lets it be and by its issuer's leave
(`made_by_leave`), and what a thing has written changes by its own word alone (`state_by_its_word`).
-/

namespace ChronologLedger

/-! ## Signatures -/

/-- A signature of the principal's, by the word of whoever has their key. -/
def Signed (c : BatchContext) (message : Digest32) (p : PrincipalId) (sig : ByteArray) : Prop := c.verify p message sig = true
/-- `p` agreed to the transition: they signed its body, or the entry that carries it, which covers the body too. -/
def Agreed (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) (a : Accepted) (p : PrincipalId) : Prop :=
  (∃ sig, some sig ∈ tx.signatures ∧ Signed c (sigPayload s.logId s.domainId a.prepared.id) p sig) ∨ c.author = some p

/-- **Every signer agreed to this transition**, for this ledger. -/
theorem signers_signed {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}
    (h : Carried c s tx a) : ∀ p ∈ tx.body.signers, Agreed c s tx a p := by
  have st := h
  have formed := st.opened
  have auth := st.authenticOk
  simp only [authenticate, bind_ok, each_ok] at auth
  obtain ⟨_, all, _⟩ := auth
  intro p hp
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  have lt : i < tx.signatures.length := formed.formed.2.1 ▸ (List.getElem?_eq_some_iff.mp hi).1
  have one := all (p, tx.signatures[i]) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hi, List.getElem?_eq_getElem lt⟩))
  unfold checkSigner at one
  dsimp only at one
  split at one
  · rename_i sig is
    simp only [bind_ok, require_ok, checkSignature] at one
    obtain ⟨_, _, _, verified⟩ := one
    exact .inl ⟨sig, is ▸ List.getElem_mem lt, by rw [← formed.home.1, ← formed.home.2]; exact verified⟩
  · exact .inr (require_ok.mp one)

/-- **Nobody's signature stands twice**, in the body and on the entry: a transition has one form for each way to sign it. -/
theorem author_unsigned {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (h : Carried c s tx a)
    {i : Nat} {p : PrincipalId} (hp : tx.body.signers[i]? = some p) : tx.signatures[i]? = some none ↔ c.author = some p := by
  have st := h
  have auth := st.authenticOk
  simp only [authenticate, bind_ok, each_ok] at auth
  obtain ⟨_, all, _⟩ := auth
  have lt : i < tx.signatures.length := st.opened.formed.2.1 ▸ (List.getElem?_eq_some_iff.mp hp).1
  have one := all (p, tx.signatures[i]) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hp, List.getElem?_eq_getElem lt⟩))
  rw [List.getElem?_eq_getElem lt]
  unfold checkSigner at one
  dsimp only at one
  split at one
  · rename_i sig is
    simp only [bind_ok, require_ok] at one
    obtain ⟨_, no, _⟩ := one
    simp [is, no]
  · rename_i is
    simp [is, require_ok.mp one]

/-- **Every statement a transition relies on was signed by all its signers**, for this ledger. -/
theorem statements_signed {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (h : Carried c s tx a) :
    ∀ x ∈ a.statements, statementDigest x.2 = .ok x.1 ∧ x.2.logId = tx.body.logId ∧ x.2.domainId = tx.body.domainId ∧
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

/-- What `h` has heard is what the program that speaks for its thing (`answered_by_its_program`: its own, or its laws' way out once that is
    convicted) answered to this very transition: the program has the name that the ask agreed to, and
    the question tells it all that `told` says. -/
def Says (c : BatchContext) (tx : TransitionIntent) (a : Accepted) (h : Heard) : Prop :=
  ∃ question raw, encodeLedgerCbor ((told c tx.body a.prepared a.statements a.loaded).question h.thing) = .ok question ∧
    c.answers h.thing.ask.program h.thing.ask.fuel question = some raw ∧ decodeAs Read.answer raw = .ok (.yes h.said)
/-- `p` gave leave for this take: they agreed to the whole transition, or are a thing whose program answered with the take. -/
def Leave (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) (a : Accepted) (g : Go) (p : PrincipalId) : Prop :=
  (Agreed c s tx a p ∧ g ∈ tx.body.gos a.prepared.id) ∨ ∃ h ∈ a.heard, h.thing.id = p ∧ Says c tx a h ∧ ∃ x ∈ h.said.takes, x.gives g

/-- What stands under a thing (`raw`: its program, then its laws) names `exit` as the way out: its laws have done so since it is under them. -/
def WayOut (raw : ByteArray) (exit : Digest32) : Prop := ∃ rest, raw.extract 32 64 = lawsId exit rest

section leave
variable {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (h : Carried c s tx a)
include h

/-- **A thing is what its program says**: every answer that counted came from the program that the thing has here, or begins with, and which the
    ledger or the transition has. There is one exception (`WayOut`): the way out may answer that the thing's own laws name. When it may is for the rules to say: in this
    ledger once the thing's own program is convicted (`way_out_of_the_convicted`). -/
theorem answered_by_its_program {x : Heard} (hx : x ∈ a.heard) : Says c tx a x ∧ hasProgram s a.prepared x.thing.ask.program = true ∧
    ∃ i, tx.body.asks[i]? = some x.thing.ask ∧ x.thing.id = x.thing.ask.id a.prepared.id i ∧
      ∀ id ∈ x.thing.ask.thing, ∃ raw, look s.said (id, .empty) = some raw ∧ (raw.extract 0 32 = x.thing.ask.program ∨ WayOut raw x.thing.ask.program) := by
  have st := h
  obtain ⟨known, _, each_⟩ := ask_ok st
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨t, answer, ht, put_, hears⟩ := each_ i x hi
  have is := hears.thing
  subst is
  have there := List.mem_of_getElem? ht
  refine ⟨?_, known _ there, ?_⟩
  · unfold putQuestion at put_
    simp only [bind_ok, recode_ok] at put_
    obtain ⟨question, hq, put_⟩ := put_
    split at put_
    · cases put_
    · rename_i raw hr
      simp only [bind_ok, recode_ok] at put_
      obtain ⟨_, _, read⟩ := put_
      exact ⟨question, raw, hq, hr, hears.said ▸ read⟩
  · obtain ⟨⟨q, j⟩, hj, ok⟩ := collect_mem st.reads.things there
    simp only [readThing, bind_ok, Except.ok.injEq] at ok
    obtain ⟨_, checked, e⟩ := ok
    rw [← e]
    refine ⟨j, List.mk_mem_zipIdx_iff_getElem?.mp hj, rfl, fun id hid => ?_⟩
    simp only [checkThing, bind_ok] at checked
    obtain ⟨_, hthing, _⟩ := checked
    rw [checkThingMeta, show q.thing = some id from hid] at hthing
    simp only at hthing
    split at hthing
    · cases hthing
    · rename_i raw found
      simp only [bind_ok, require_ok] at hthing
      obtain ⟨_, prog, laws⟩ := hthing
      refine ⟨raw, found, ?_⟩
      have formed := st.opened.asks
      simp only [checkAskShapes, require_ok] at formed
      have shape := (formed.1 q (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hj))).2.2.2.2.2.2
      unfold Ask.own at prog
      cases hi : q.instead with
      | none => rw [hi] at prog; exact .inl prog
      | some own =>
        obtain ⟨_, named⟩ := shape.2.1 own hi
        rw [named] at laws
        refine .inr ⟨own.rest, ?_⟩
        split at laws
        · exact Option.some.inj laws
        · cases laws

/-- Whoever has a say in the transition agreed to it: as a signer, or as a thing that answered yes. -/
def Spoke (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) (a : Accepted) (p : PrincipalId) : Prop :=
  Agreed c s tx a p ∨ ∃ h ∈ a.heard, h.thing.id = p ∧ Says c tx a h
theorem speaks_spoke {p : PrincipalId} (speaks : Speaks tx.body a.loaded p) : Spoke c s tx a p := by
  rcases speaks with signs | asked
  · exact .inl (signers_signed h p signs)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp asked
    obtain ⟨_, len, each_⟩ := ask_ok h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
    have at_ : i < a.heard.length := len ▸ (List.getElem?_eq_some_iff.mp hi).1
    have there := List.getElem?_eq_getElem at_
    obtain ⟨t', _, ht', _, hears⟩ := each_ i _ there
    cases hi.symm.trans ht'
    have mem := List.mem_of_getElem? there
    exact .inr ⟨_, mem, congrArg (·.id) hears.thing, (answered_by_its_program h mem).1⟩

/-- **Nobody uses up what somebody else may want to carry out**: whoever's account the mark lies at signed, or is a thing whose program answered
    that it takes the mark. That somebody may do something with the thing is not enough. -/
theorem once_by_leave : Agreed c s tx a tx.body.once.at_ ∨ ∃ x ∈ a.heard, x.thing.id = tx.body.once.at_ ∧ Says c tx a x ∧ x.said.once = true := by
  rcases h.once with signs | ⟨x, hx, is, once⟩
  · exact .inl (signers_signed h _ signs)
  · exact .inr ⟨x, hx, is, (answered_by_its_program h hx).1, once⟩
/-- **Nobody issues in another's name**: an asset is defined by the leave of its issuer. -/
theorem defined_by_leave {d : ResourceDescriptor} (hd : d ∈ tx.body.definitions) : Spoke c s tx a d.issuerPrincipalId :=
  speaks_spoke h (h.reads.defines d hd).2.1

private theorem takes_are {g : Go} (hg : g ∈ a.settled.takes) : g ∈ a.loaded.takes ∨ g ∈ a.heard.flatMap (·.takes) := by
  rw [h.takes] at hg
  exact List.mem_append.mp hg
private theorem heard_leave {g : Go} (hg : g ∈ a.heard.flatMap (·.takes)) : ∃ x ∈ a.heard, Leave c s tx a g x.thing.id ∧
    match g.mints with | none => g.by_ = x.thing.id | some y => mayMint (s.ledgered tx.body) (· == x.thing.id) y g.by_ = .ok () := by
  obtain ⟨i, x, y, hi, _, hy, _, al⟩ := heard_take h hg
  have mem := List.mem_of_getElem? hi
  exact ⟨x, mem, .inr ⟨x, mem, rfl, (answered_by_its_program h mem).1, y.1, hy, al.gives⟩, al.by_⟩

/-- **Everybody in whose name something is taken gave leave for that very take**, but for an asset, which speaks for what is made of
    it (`made_by_leave`). -/
theorem takes_by_leave {g : Go} (hg : g ∈ a.settled.takes) (own : g.mints = none) : Leave c s tx a g g.by_ := by
  rcases takes_are h hg with hg | hg
  · have reads := h.reads
    have signs := reads.leave g hg
    simp only [checkTake, own, require_ok] at signs
    exact .inl ⟨signers_signed h _ signs, reads.takes ▸ hg⟩
  · obtain ⟨x, _, leave, by_⟩ := heard_leave h hg
    rw [own] at by_
    exact by_ ▸ leave

omit h in
private theorem mint_ok {l : Ledgered} {speaks : PrincipalId → Bool} {y : SupplyOf} {p : PrincipalId} (ok : mayMint l speaks y p = .ok ()) :
    p = assetPrincipal y.resourceId ∧ ∃ d, l.definitions y.resourceId = some d ∧ (d.mintedBy = .issuer ∨ y.resourceId ∈ l.brought.map (·.resourceId)) ∧ speaks d.issuerPrincipalId = true := by
  unfold mayMint at ok
  split at ok
  · cases ok
  · rename_i d hd
    simp only [bind_ok, require_ok] at ok
    obtain ⟨_, may, own, issuer⟩ := ok
    exact ⟨own, d, hd, may, issuer⟩
/-- **Nothing is made of an asset but as its definition lets it be**: in the asset's name, by the leave of its issuer for that very take, and of
    one whose issuer may not make more only in the transition that defines it. -/
theorem made_by_leave {g : Go} (hg : g ∈ a.settled.takes) {y : SupplyOf} (made : g.mints = some y) :
    g.by_ = assetPrincipal y.resourceId ∧ ∃ d, a.next.definition? y.resourceId = some d ∧
      (d.mintedBy = .issuer ∨ y.resourceId ∈ tx.body.definitions.map (·.resourceId)) ∧ Leave c s tx a g d.issuerPrincipalId := by
  have known : ∀ d, (s.ledgered tx.body).definitions y.resourceId = some d → a.next.definition? y.resourceId = some d := fun d e => by
    rw [LedgerState.definition?, (carried_deals h).definitions]; exact e
  rcases takes_are h hg with hg | hg
  · have reads := h.reads
    have ok := reads.leave g hg
    simp only [checkTake, made] at ok
    obtain ⟨own, d, hd, may, issuer⟩ := mint_ok ok
    exact ⟨own, d, known d hd, may, .inl ⟨signers_signed h _ (of_decide_eq_true issuer), reads.takes ▸ hg⟩⟩
  · obtain ⟨x, _, leave, by_⟩ := heard_leave h hg
    rw [made] at by_
    obtain ⟨own, d, hd, may, issuer⟩ := mint_ok by_
    exact ⟨own, d, known d hd, may, (beq_iff_eq.mp issuer) ▸ leave⟩

/-! ## What things have written -/

/-- What a thing's answer says of a key of its own: under the empty one, which program and which laws it has from now on, if that changes. -/
def Heard.writes (x : Heard) (key : ByteArray) : Prop :=
  (key = .empty ∧ (x.said.over = true ∨ x.said.becomes.isSome ∨ x.said.laws.isSome ∨ x.thing.ask.thing = none)) ∨ ∃ p ∈ x.said.state, ∃ k, x.thing.ask.reads[p.at_]? = some k ∧ k.at_ = none ∧ k.key = key

omit h in
private theorem setSaid_other {said : Said} {k j : PrincipalId × ByteArray} {v : Option ByteArray} (ne : k ≠ j) : look (setSaid said k v) j = look said j := by
  cases v with
  | some v => simp only [setSaid, look_put, ite_eq_right ne]
  | none => simp only [setSaid, look_filter, ite_eq_right ne]

omit h in
private theorem write_other {x : Heard} {said : Said} {id : PrincipalId} {key : ByteArray}
    (own : ∀ p ∈ x.said.state, (x.thing.ask.reads[p.at_]?).any (·.at_.isNone) = true) (no : ¬(x.thing.id = id ∧ x.writes key)) :
    look (x.write said) (id, key) = look said (id, key) := by
  have puts : ∀ (ps : List Puts) (said : Said), (∀ p ∈ ps, p ∈ x.said.state) →
      look (ps.foldl (fun s p => match x.thing.ask.reads[p.at_]? with | some k => setSaid s (x.thing.id, k.key) p.value | none => s) said) (id, key) = look said (id, key) := by
    intro ps
    induction ps with
    | nil => intro _ _; rfl
    | cons p ps ih =>
      intro said all
      rw [List.foldl_cons, ih _ fun q hq => all q (List.mem_cons_of_mem _ hq)]
      have mem := all p List.mem_cons_self
      split
      · rename_i k hk
        refine setSaid_other fun e => no ?_
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        have := own p mem
        rw [hk] at this
        exact ⟨e1, .inr ⟨p, mem, k, hk, by simpa using this, e2⟩⟩
      · rfl
  refine (puts _ _ fun _ h => h).trans ?_
  have none_ : ∀ v, (x.said.over = true ∨ x.said.becomes.isSome ∨ x.said.laws.isSome ∨ x.thing.ask.thing = none) → look (setSaid said (x.thing.id, .empty) v) (id, key) = look said (id, key) := fun v changes =>
    setSaid_other fun e => no ⟨(Prod.mk.inj e).1, .inl ⟨(Prod.mk.inj e).2.symm, changes⟩⟩
  split
  · rename_i over; exact none_ _ (.inl over)
  · split
    · rename_i q e
      refine none_ _ ?_
      unfold afterAnswer at e
      split at e
      · rename_i changes
        rcases changes with n | b | l
        · exact .inr (.inr (.inr (Option.isNone_iff_eq_none.mp n)))
        · exact .inr (.inl b)
        · exact .inr (.inr (.inl l))
      · cases e
    · rfl

/-- **What a thing has written changes by its own word alone**: if anything is different afterwards, the thing was asked, the program that speaks for it answered yes,
    and the answer says so of this very key. -/
theorem state_by_its_word {id : PrincipalId} {key : ByteArray} (new : look a.next.said (id, key) ≠ look s.said (id, key)) :
    ∃ x ∈ a.heard, x.thing.id = id ∧ Says c tx a x ∧ x.writes key := by
  refine Classical.byContradiction fun no => new ?_
  have st := h
  have is : a.next.said = a.heard.foldl (fun said h => h.write said) s.said := by rw [st.nextIs]; rfl
  have own : ∀ x ∈ a.heard, ∀ p ∈ x.said.state, (x.thing.ask.reads[p.at_]?).any (·.at_.isNone) = true := by
    intro x hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨_, _, _, _, hears⟩ := (ask_ok st).2.2 i x hi
    exact hears.thing ▸ hears.own
  have all : ∀ (xs : List Heard) (said : Said), (∀ x ∈ xs, x ∈ a.heard) → look (xs.foldl (fun said h => h.write said) said) (id, key) = look said (id, key) := by
    intro xs
    induction xs with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro said mem
      have hx := mem x List.mem_cons_self
      rw [List.foldl_cons, ih _ fun y hy => mem y (List.mem_cons_of_mem _ hy), write_other (own x hx) fun ⟨e, w⟩ => no ⟨x, hx, e, (answered_by_its_program h hx).1, w⟩]
  rw [is, all _ _ fun _ h => h]

omit h in
/-- No thing gets rid of its laws: whatever it answers, it is gone or is under some afterwards. -/
theorem laws_stay {x : Heard} (had : x.thing.ask.laws.isSome) {program : Digest32} {laws : Option Digest32}
    (is : afterAnswer x.thing.ask x.said = some (program, laws)) : laws.isSome := by
  unfold afterAnswer at is
  split at is
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj is)
    simp [Option.isSome_or, had]
  · cases is

end leave

/-! ## What the rules add -/

theorem heard_by_the_rules {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (h : transition c s tx = .accepted a) {x : Heard} (hx : x ∈ a.heard) :
    ∃ y : (Thing × Answer) × Nat, Hears { a.allowed s tx.body with admitted := some s.admitted } y.1.1 y.1.2 y.2 x := by
  have ok := (accepted_stages h).askOk
  simp only [askStage, bind_ok, require_ok, Except.ok.injEq] at ok
  obtain ⟨_, _, _, _, _, heard, _, _, rfl⟩ := ok
  obtain ⟨y, _, ok⟩ := collect_mem heard hx
  exact ⟨y, hearThing_ok ok⟩

/-- **The way out answers only for what was convicted** under the laws that name it. -/
theorem way_out_of_the_convicted {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (h : transition c s tx = .accepted a) {i : Nat} {q : Ask}
    (hq : tx.body.asks[i]? = some q) {own : Instead} (instead : q.instead = some own) :
    ∃ l, q.laws = some l ∧ ∃ rec, look s.admitted (admittedId l own.program) = some rec ∧ rec.convicted.isSome = true := by
  have st := accepted_stages h
  have reads := st.readOk
  simp only [readStage, bind_ok] at reads
  obtain ⟨_, things, _⟩ := reads
  obtain ⟨t, _, ok⟩ := collect_get things (show tx.body.asks.zipIdx[i]? = some (q, i) by simp [List.getElem?_zipIdx, hq])
  simp only [readThing, checkThing, bind_ok] at ok
  obtain ⟨_, ⟨_, _, law⟩, _⟩ := ok
  have formed := (syntax_ok st.syntaxOk).asks
  simp only [checkAskShapes, require_ok] at formed
  obtain ⟨_, named⟩ := (formed.1 q (List.mem_of_getElem? hq)).2.2.2.2.2.2.2.1 own instead
  refine ⟨_, named, ?_⟩
  simp only [byRules, checkThingLaws, named, instead, requireConvicted] at law
  split at law
  · cases law
  · rename_i rec there
    exact ⟨rec, there, require_ok.mp law⟩

/-- **A thing goes over only to what was let in**: if its answer gives it another program or other laws, then the program it has from now on was let in
    under the laws it is under from now on, and is not convicted under them. The laws are those that the entry names. So no thing gets rid of its laws, and
    the way out can't bring in what nobody has checked either. -/
theorem goes_over_to_what_was_let_in {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (h : transition c s tx = .accepted a) {x : Heard} (hx : x ∈ a.heard) {program laws : Digest32}
    (changes : x.said.becomes.isSome ∨ x.said.laws.isSome) (is : afterAnswer x.thing.ask x.said = some (program, some laws)) :
    (∃ rec, look s.admitted (admittedId laws program) = some rec ∧ rec.convicted = none) ∧ (x.thing.ask.laws = some laws ∨ x.thing.ask.nextLaws = some laws) := by
  obtain ⟨⟨⟨t, answer⟩, i⟩, hears⟩ := heard_by_the_rules h hx
  have letIn := hears.letIn
  rw [← hears.thing] at letIn
  unfold afterAnswer at is
  split at is
  · obtain ⟨rfl, after⟩ := Prod.mk.inj (Option.some.inj is)
    simp only [byRules, checkBecomes, after, ite_eq_left changes, requireAdmitted] at letIn
    refine ⟨?_, ?_⟩
    · split at letIn
      · cases letIn
      · rename_i rec there
        exact ⟨rec, there, Option.isNone_iff_eq_none.mp (require_ok.mp letIn)⟩
    · cases l : x.said.laws with
      | none => rw [l, Option.none_or] at after; exact .inl after
      | some n =>
        rw [l, Option.some_or] at after
        exact .inr (hears.thing ▸ hears.laws laws (by rw [l]; exact after))
  · cases is

/-! ## Balances -/

/-- That what a source names has the length of an id. -/
def RowSource.sized : RowSource → Prop
  | .balance k => k.1.size = 32 ∧ k.2.size = 32
  | .row id => id.size = 32
  | .supply x => x.what.size = 32
/-- That every id a transition names something by has the length of one. Whatever was read from bytes has it (`read_sized`). -/
structure Sized (b : IntentBody) : Prop where
  takes : ∀ t ∈ b.takes, t.by_.size = 32
  sources : ∀ x ∈ b.sources, x.sized
  things : ∀ q ∈ b.asks, ∀ id ∈ q.thing, id.size = 32
  freezes : ∀ f ∈ b.freezes, f.of_.resourceId.size = 32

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
theorem read_sized {v : CborVal} {b : IntentBody} (h : Read.intentBody v = .ok b) : Sized b := by
  simp only [Read.intentBody, bind_ok] at h
  obtain ⟨fs, _, h⟩ := h
  split at h
  · simp only [bind_ok] at h
    obtain ⟨sources, hs, takes, ht, _, _, freezes, hf, _, _, asks, hq, h⟩ := h
    have same : b.sources = sources ∧ b.takes = takes ∧ b.asks = asks ∧ b.freezes = freezes := by
      repeat (obtain ⟨_, _, h⟩ := h)
      exact ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨fun t m => ?_, fun x m => ?_, fun q m id hid => ?_, fun f m => ?_⟩
    · obtain ⟨w, hw⟩ := listed_read ht t (same.2.1 ▸ m)
      simp only [Read.rowTake, bind_ok] at hw
      obtain ⟨_, _, hw⟩ := hw
      split at hw
      · simp only [bind_ok] at hw
        obtain ⟨_, _, _, _, p, hp, hw⟩ := hw
        repeat (obtain ⟨_, _, hw⟩ := hw)
        exact digest_size hp
      · cases hw
    · obtain ⟨w, hw⟩ := listed_read hs _ (same.1 ▸ m)
      simp only [Read.rowSource, bind_ok] at hw
      obtain ⟨_, _, hw⟩ := hw
      split at hw
      · obtain ⟨_, _, hw⟩ := bind_ok.mp hw
        split at hw
        · obtain ⟨p, hp, hw⟩ := bind_ok.mp hw
          obtain ⟨r, hr, hw⟩ := bind_ok.mp hw
          cases hw; exact ⟨digest_size hp, digest_size hr⟩
        · cases hw
      · obtain ⟨_, _, hw⟩ := bind_ok.mp hw
        split at hw
        · obtain ⟨p, hp, hw⟩ := bind_ok.mp hw; cases hw; exact digest_size hp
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
    · obtain ⟨w, hw⟩ := listed_read hq q (same.2.2.1 ▸ m)
      simp only [Read.ask, bind_ok] at hw
      obtain ⟨_, _, hw⟩ := hw
      split at hw
      · simp only [bind_ok] at hw
        obtain ⟨t, ht, hw⟩ := hw
        have : q.thing = t := by
          repeat (obtain ⟨_, _, hw⟩ := hw)
          rfl
        exact opt_size ht id (this ▸ hid)
      · cases hw
    · obtain ⟨w, hw⟩ := listed_read hf f (same.2.2.2 ▸ m)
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
  have h := Nat.add_right_cancel h
  unfold fromBigEndian at h
  rw [← Array.foldl_toList, ← Array.foldl_toList] at h
  exact ByteArray.ext (Array.toList_inj.mp (folds _ _ 0 0 (show p.data.toList.length = q.data.toList.length from hp.trans hq.symm) h).2)

private theorem drawn_from {srcs : List RowSource} {ts : List Go} {k : AccountKey} (h : 0 < takenOut srcs ts k) : ∃ t ∈ ts, srcs[t.row]? = some (.balance k) := by
  refine Classical.byContradiction fun no => ?_
  have : takenOut srcs ts k = 0 := Rows.sum_zero fun p hp => ite_eq_right fun e => no ?_
  · omega
  · obtain ⟨t, ht, hp⟩ := List.mem_flatMap.mp hp
    refine ⟨t, ht, ?_⟩
    unfold Go.drawn at hp
    split at hp
    · rename_i j is
      rw [List.mem_singleton] at hp; subst hp
      exact is.trans (congrArg (fun k => some (RowSource.balance k)) e)
    · cases hp

section balances
variable {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (h : Carried c s tx a)
include h

/-- What a transition names people by was read from bytes. -/
theorem accepted_sized : Sized tx.body := by
  have back := h.opened.reads
  unfold readsBack at back
  split at back
  · split at back
    · rename_i bytes _ b read
      simp only [decide_eq_true_eq] at back
      subst back
      unfold decodeAs at read
      split at read
      · exact read_sized read
      · cases read
    · cases back
  · cases back

/-- **Only the owner takes from an account**: a balance has no terms, so nobody else could be let to. -/
theorem account_by_owner {t : Go} (ht : t ∈ a.settled.takes) {k : AccountKey} (from_ : tx.body.sources[t.row]? = some (.balance k)) :
    t.by_ = k.1 ∧ Leave c s tx a t k.1 := by
  have sized := accepted_sized h
  have d := carried_deals h
  obtain ⟨_, dealt⟩ := d.dealt
  obtain ⟨_, ok⟩ := deal_is_ok dealt
  obtain ⟨_, r, hr, may⟩ := ok.allowed _ (List.mem_map_of_mem ht)
  obtain ⟨r', hr', is⟩ := d.rests.row from_
  have : r = r' := Option.some.inj (hr.symm.trans hr')
  subst this
  simp only [loadRow, Except.ok.injEq] at is
  subst is
  have same : placeOf t.by_ = placeOf k.1 := by
    simp [Rows.may, Rows.own, Rows.plain, Go.law] at may
    exact of_decide_eq_true may
  have none : t.mints = none := by rw [d.rests.mints t ht, mintsOf, from_]; rfl
  have long : t.by_.size = 32 := by
    rcases takes_are h ht with m | m
    · rw [h.reads.takes] at m
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp m
      exact sized.takes u.1 (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hu))
    · obtain ⟨x, hx, _, by_⟩ := heard_leave h m
      rw [none] at by_
      obtain ⟨_, _, i, hi, is, _⟩ := answered_by_its_program h hx
      rw [by_, is, Ask.id]
      cases hq : x.thing.ask.thing with
      | none => exact sha256_size _
      | some id => exact sized.things _ (List.mem_of_getElem? hi) id hq
  have one := placeOf_inj long ((sized.sources _ (List.mem_of_getElem? from_)).1) same
  exact ⟨one, one ▸ takes_by_leave h ht none⟩

/-- **Accounts move by what the takes say, and no other account moves**, and what is taken out was there before: no payment is spent in
    the transition that makes it. -/
theorem accounts_exact (good : Good s) (k : AccountKey) :
    balanceOf a.next.accounts k + takenOut tx.body.sources a.settled.takes k = balanceOf s.accounts k + paidIn a.loaded.rows a.settled.takes k ∧
    takenOut tx.body.sources a.settled.takes k ≤ balanceOf s.accounts k := by
  obtain ⟨_, each_, most⟩ := accounts_step good (carried_deals h)
  exact ⟨each_ k, most k⟩

/-- **A balance falls only by its owner's leave**: through a take from that very account, which its owner agreed to, or which the
    program that speaks for the thing it belongs to answered with (`answered_by_its_program`). -/
theorem balance_falls_by_leave (good : Good s) {k : AccountKey} (less : balanceOf a.next.accounts k < balanceOf s.accounts k) :
    ∃ t ∈ a.settled.takes, tx.body.sources[t.row]? = some (.balance k) ∧ t.by_ = k.1 ∧ Leave c s tx a t k.1 := by
  have moved := accounts_exact h good k
  obtain ⟨t, ht, from_⟩ := drawn_from (srcs := tx.body.sources) (ts := a.settled.takes) (k := k) (by omega)
  exact ⟨t, ht, from_, account_by_owner h ht from_⟩

end balances

end ChronologLedger
