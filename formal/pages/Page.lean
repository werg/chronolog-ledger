/-!
# Pages whose facts and actions are not theirs

A page is written freely, in `View`: its words, its layout, its pictures, what comes next. What it cannot write is what the ledger says and what is sent to it. It
names them, `fact` and `act`, and `draw` puts them there. **The theorems below are about every page**, so nobody who writes one has to prove anything.
-/

namespace Page

inductive Tone | plain | quiet | strong | title | good | bad
/-- All of these keep what lies in them apart: nothing in one covers anything outside of it, or beside it. -/
inductive Layout | stack | row | card | table | line

/-- A picture, or anything else that is only to be looked at: any elements and attributes. It is drawn in a box of its own that it can't paint outside of,
    and there is no way to put a fact or an action into it. -/
inductive Art
  | nothing
  | both (a b : Art)
  | text (s : String)
  | el (tag : String) (attrs : List (String × String)) (inside : Art)

/-- What a page is about: somebody's part of a ledger, say. -/
structure World where
  /-- What the device knows of it. **No page is given this.** -/
  State : Type
  /-- What a page can ask to have shown, and the lists that it can go through. -/
  Fact : Type
  Among : Type
  Key : Type
  /-- What a page can ask to have offered, and what is then sent. -/
  Act : Type
  Request : Type
  shows : State → Fact → String
  members : State → Among → List Key
  /-- What it comes to now. Nothing, if it can't be done. -/
  comesTo : State → Act → Option Request
  /-- A request in words. It is always on the button. -/
  words : State → Request → String
  /-- What the device knows once it was sent, and what became of it, as far as that is known. -/
  sending : State → Request → State
  became : State → Request → Tone × String
  same : DecidableEq Act

/-- What a page says is to be seen. `M` is what can happen in it. -/
inductive View (w : World) (M : Type)
  | nothing
  | both (a b : View w M)
  | text (tone : Tone) (s : String)
  | box (layout : Layout) (inside : View w M)
  | art (width height : Nat) (a : Art)
  | go (s : String) (then_ : M)
  | field (label value : String) (then_ : String → M)
  | fact (tone : Tone) (f : w.Fact)
  | each (l : w.Among) (row : w.Key → View w M)
  | act (a : w.Act) (otherwise : String)

/-- What is on the screen. -/
inductive Screen (R M : Type)
  | nothing
  | both (a b : Screen R M)
  | text (tone : Tone) (s : String)
  | box (layout : Layout) (inside : Screen R M)
  | art (width height : Nat) (a : Art)
  | go (s : String) (then_ : M)
  | field (label value : String) (then_ : String → M)
  /-- Out of the ledger. It looks like nothing that the page can draw. -/
  | fact (tone : Tone) (s : String)
  /-- A button that sends `request`, with its words on it. -/
  | send (words : String) (request : R)
  /-- What stands there while there is nothing to send. -/
  | cannot (s : String)
  /-- What became of what was sent, where its button was. -/
  | sent (tone : Tone) (s : String)

variable {w : World} {M : Type}

def View.all (vs : List (View w M)) : View w M := vs.foldr .both .nothing
def Screen.all {R : Type} (vs : List (Screen R M)) : Screen R M := vs.foldr .both .nothing

/-- What a button sends, with the act that it came of. -/
abbrev World.Sends (w : World) := w.Act × w.Request

/-- Once something was sent there is no button that sends. So whoever presses twice sends once. -/
def offer (s : w.State) (sent : Option w.Sends) (a : w.Act) (otherwise : String) : Screen w.Sends M :=
  match sent, w.comesTo s a with
  | none, some r => .send (w.words s r) (a, r)
  | none, none => .cannot otherwise
  | some (b, r), can => match w.same a b with
    | isTrue _ => .sent (w.became s r).1 (w.became s r).2
    | isFalse _ => .cannot ((can.map (w.words s)).getD otherwise)

def draw (s : w.State) (sent : Option w.Sends) : View w M → Screen w.Sends M
  | .nothing => .nothing
  | .both a b => .both (draw s sent a) (draw s sent b)
  | .text t x => .text t x
  | .box l v => .box l (draw s sent v)
  | .art x y a => .art x y a
  | .go x m => .go x m
  | .field l v m => .field l v m
  | .fact t f => .fact t (w.shows s f)
  | .each l row => .all ((w.members s l).map fun k => draw s sent (row k))
  | .act a otherwise => offer s sent a otherwise

/-- A page as its author writes it. It isn't told what the ledger says, only that somebody did something in it. -/
structure Page (w : World) where
  Model : Type
  Happens : Type
  start : Model
  next : Model → Happens → Model
  /-- Where it goes on once somebody saw what became of what they sent. -/
  after : Model → Model := id
  view : Model → View w Happens

/-- What is on the screen, whole. -/
def Page.screen (p : Page w) (m : p.Model) (s : w.State) (sent : Option w.Sends := none) : Screen w.Sends p.Happens := draw s sent (p.view m)

-- ---- What holds of every page

/-- Something is on the screen, however deep. -/
inductive Screen.Has {R M : Type} : Screen R M → Screen R M → Prop
  | here (x) : Has x x
  | left {x a b} : Has a x → Has (.both a b) x
  | right {x a b} : Has b x → Has (.both a b) x
  | inside {x l a} : Has a x → Has (.box l a) x

theorem Screen.has_all {R M : Type} {x : Screen R M} (nothing : x ≠ .nothing) (both : ∀ a b, x ≠ .both a b) : ∀ {vs : List (Screen R M)}, (Screen.all vs).Has x → ∃ v ∈ vs, v.Has x
  | [], h => by cases h; exact absurd rfl nothing
  | v :: vs, h => by
    cases h with
    | here => exact absurd rfl (both _ _)
    | left h => exact ⟨v, List.mem_cons_self, h⟩
    | right h =>
      obtain ⟨u, m, h⟩ := has_all nothing both h
      exact ⟨u, List.mem_cons_of_mem _ m, h⟩

variable {s : w.State} {sent : Option w.Sends}

/-- **Whatever is shown as a fact is one.** -/
theorem facts_true {t : Tone} {x : String} : ∀ {v : View w M}, (draw s sent v).Has (.fact t x) → ∃ f, x = w.shows s f
  | .nothing, h | .text .., h | .art .., h | .go .., h | .field .., h => by cases h
  | .both a b, h => by cases h with
    | left h => exact facts_true h
    | right h => exact facts_true h
  | .box l v, h => by cases h with | inside h => exact facts_true h
  | .fact t f, h => by cases h; exact ⟨f, rfl⟩
  | .each l row, h => by
    obtain ⟨_, m, h⟩ := Screen.has_all (by simp) (by simp) h
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp m
    exact facts_true h
  | .act a o, h => by simp only [draw, offer] at h; repeat' split at h
                      all_goals cases h

/-- **A button sends what stands on it**, only what can be done as the ledger is, and only while nothing was sent that somebody didn't go on from. -/
theorem sends_what_it_says {x : String} {r : w.Sends} : ∀ {v : View w M}, (draw s sent v).Has (.send x r) → x = w.words s r.2 ∧ sent = none ∧ w.comesTo s r.1 = some r.2
  | .nothing, h | .text .., h | .art .., h | .go .., h | .field .., h | .fact .., h => by cases h
  | .both a b, h => by cases h with
    | left h => exact sends_what_it_says h
    | right h => exact sends_what_it_says h
  | .box l v, h => by cases h with | inside h => exact sends_what_it_says h
  | .each l row, h => by
    obtain ⟨_, m, h⟩ := Screen.has_all (by simp) (by simp) h
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp m
    exact sends_what_it_says h
  | .act a o, h => by
    simp only [draw, offer] at h
    split at h
    · rename_i r' is; cases h; exact ⟨rfl, rfl, is⟩
    · cases h
    · split at h <;> cases h

/-- **What is said to have become of something is about what was sent.** -/
theorem became_true {t : Tone} {x : String} : ∀ {v : View w M}, (draw s sent v).Has (.sent t x) → ∃ a r, sent = some (a, r) ∧ (t, x) = w.became s r
  | .nothing, h | .text .., h | .art .., h | .go .., h | .field .., h | .fact .., h => by cases h
  | .both a b, h => by cases h with
    | left h => exact became_true h
    | right h => exact became_true h
  | .box l v, h => by cases h with | inside h => exact became_true h
  | .each l row, h => by
    obtain ⟨_, m, h⟩ := Screen.has_all (by simp) (by simp) h
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp m
    exact became_true h
  | .act a o, h => by
    simp only [draw, offer] at h
    split at h
    · cases h
    · cases h
    · split at h
      · cases h; exact ⟨_, _, rfl, rfl⟩
      · cases h

/-- The page's own part of a screen: blanks where a fact or an action is. -/
def Screen.own {R M : Type} : Screen R M → Screen Unit M
  | .nothing => .nothing
  | .both a b => .both a.own b.own
  | .text t x => .text t x
  | .box l v => .box l v.own
  | .art x y a => .art x y a
  | .go x m => .go x m
  | .field l v m => .field l v m
  | .fact t _ => .fact t ""
  | .send .. | .cannot _ | .sent .. => .cannot ""

theorem own_all {R M : Type} (vs : List (Screen R M)) : (Screen.all vs).own = Screen.all (vs.map Screen.own) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [Screen.all, List.foldr, Screen.own, List.map] at ih ⊢; rw [ih]

/-- **Neither part gets into the other.** Whatever the ledger says, the page's own words, pictures and steps are the same, as long as the lists have the same
    members. So nothing that a page writes by itself can depend on an amount. -/
theorem apart {s t : w.State} {sent then_ : Option w.Sends} (same : ∀ l, w.members s l = w.members t l) : ∀ v : View w M, (draw s sent v).own = (draw t then_ v).own
  | .nothing | .text .. | .art .. | .go .. | .field .. | .fact .. => rfl
  | .both a b => by simp only [draw, Screen.own, apart (sent := sent) (then_ := then_) same a, apart (sent := sent) (then_ := then_) same b]
  | .box l v => by simp only [draw, Screen.own, apart (sent := sent) (then_ := then_) same v]
  | .each l row => by
    simp only [draw, own_all, List.map_map, same]
    congr 1; exact List.map_congr_left fun k _ => apart same (row k)
  | .act a o => by
    have blank : ∀ {s : w.State} {sent : Option w.Sends}, (offer s sent a o : Screen w.Sends M).own = .cannot "" := by
      intro s sent; simp only [offer]; repeat' split
      all_goals rfl
    simp only [draw, blank]

-- ---- The document: every element, what is on it, and what listens there

/-- What comes of something that somebody does: the page goes on, a request is sent, or they saw what became of one. -/
inductive Effect (R M : Type)
  | goes (m : M)
  | sends (r : R)
  | seen

inductive Listens (E : Type)
  | no
  | click (e : E)
  | input (e : String → E)

inductive Tag | div | p | span | button | label | input
inductive Attr
  | class_ (s : String)
  | value (s : String)
  | disabled

/-- What the browser is given. It makes these elements and no others, with these attributes and listeners and no others. -/
inductive Doc (E : Type)
  | nothing
  | both (a b : Doc E)
  | text (s : String)
  | el (tag : Tag) (attrs : List Attr) (listens : Listens E) (inside : Doc E)
  /-- A box that nothing gets out of, neither to be seen nor to be pressed. -/
  | art (width height : Nat) (a : Art)

def Tone.name : Tone → String
  | .plain => "plain" | .quiet => "quiet" | .strong => "strong" | .title => "title" | .good => "good" | .bad => "bad"
def Layout.name : Layout → String
  | .stack => "stack" | .row => "row" | .card => "card" | .table => "table" | .line => "line"

variable {R : Type}

def Screen.doc : Screen R M → Doc (Effect R M)
  | .nothing => .nothing
  | .both a b => .both a.doc b.doc
  | .text t s => .el .p [.class_ ("text " ++ t.name)] .no (.text s)
  | .box l v => .el .div [.class_ ("box " ++ l.name)] .no v.doc
  | .art x y a => .art x y a
  | .go s m => .el .button [.class_ "go"] (.click (.goes m)) (.text s)
  | .field l v m => .el .label [.class_ "field"] .no (.both (.el .span [] .no (.text l)) (.el .input [.value v] (.input fun s => .goes (m s)) .nothing))
  | .fact t s => .el .p [.class_ ("fact " ++ t.name)] .no (.text s)
  | .send s r => .el .button [.class_ "send"] (.click (.sends r)) (.text s)
  | .cannot s => .el .button [.class_ "cannot", .disabled] .no (.text s)
  | .sent t s => .el .div [.class_ "sent"] .no (.both (.el .p [.class_ ("fact " ++ t.name)] .no (.text s)) (.el .button [.class_ "go"] (.click .seen) (.text "OK")))

inductive Doc.Has {E : Type} : Doc E → Doc E → Prop
  | here (x) : Has x x
  | left {x a b} : Has a x → Has (.both a b) x
  | right {x a b} : Has b x → Has (.both a b) x
  | inside {x t l h a} : Has a x → Has (.el t l h a) x

/-- What a button of a screen does, and how it looks. -/
def Screen.Button (v : Screen R M) (cls words : String) (e : Effect R M) : Prop :=
  (∃ m, v.Has (.go words m) ∧ cls = "go" ∧ e = .goes m) ∨ (∃ r, v.Has (.send words r) ∧ cls = "send" ∧ e = .sends r) ∨ (∃ t s, v.Has (.sent t s) ∧ cls = "go" ∧ words = "OK" ∧ e = .seen)

theorem Screen.Button.up {v u : Screen R M} {cls words : String} {e : Effect R M} (up : ∀ {x}, v.Has x → u.Has x) : v.Button cls words e → u.Button cls words e
  | .inl ⟨m, h, r⟩ => .inl ⟨m, up h, r⟩
  | .inr (.inl ⟨q, h, r⟩) => .inr (.inl ⟨q, up h, r⟩)
  | .inr (.inr ⟨t, s, h, r⟩) => .inr (.inr ⟨t, s, up h, r⟩)

/-- **What a click does stands on the element**: a button of the page's own only goes on in the page, and one that sends has the request's words on it. -/
theorem clicks {tag : Tag} {attrs : List Attr} {e : Effect R M} {inside : Doc (Effect R M)} : ∀ {v : Screen R M}, v.doc.Has (.el tag attrs (.click e) inside) →
    tag = .button ∧ ∃ cls words, attrs = [.class_ cls] ∧ inside = .text words ∧ v.Button cls words e
  | .nothing, h | .art .., h => by cases h
  | .text .., h | .fact .., h | .cannot _, h => by cases h with | inside h => cases h
  | .field .., h => by cases h with | inside h => cases h with
    | left h => cases h with | inside h => cases h
    | right h => cases h with | inside h => cases h
  | .go s m, h => by cases h with
    | here => exact ⟨rfl, _, _, rfl, rfl, .inl ⟨m, .here _, rfl, rfl⟩⟩
    | inside h => cases h
  | .send s r, h => by cases h with
    | here => exact ⟨rfl, _, _, rfl, rfl, .inr (.inl ⟨r, .here _, rfl, rfl⟩)⟩
    | inside h => cases h
  | .sent t s, h => by cases h with | inside h => cases h with
    | left h => cases h with | inside h => cases h
    | right h => cases h with
      | here => exact ⟨rfl, _, _, rfl, rfl, .inr (.inr ⟨t, s, .here _, rfl, rfl, rfl⟩)⟩
      | inside h => cases h
  | .box l v, h => by cases h with | inside h => obtain ⟨t, c, s, a, i, b⟩ := clicks h; exact ⟨t, c, s, a, i, b.up .inside⟩
  | .both a b, h => by cases h with
    | left h => obtain ⟨t, c, s, a, i, b⟩ := clicks h; exact ⟨t, c, s, a, i, b.up .left⟩
    | right h => obtain ⟨t, c, s, a, i, b⟩ := clicks h; exact ⟨t, c, s, a, i, b.up .right⟩

/-- **What is typed goes to the page, and nowhere else.** The input is that of a field of the page, shows what the page has for it, and never sends anything. -/
theorem inputs {tag : Tag} {attrs : List Attr} {e : String → Effect R M} {inside : Doc (Effect R M)} : ∀ {v : Screen R M}, v.doc.Has (.el tag attrs (.input e) inside) →
    tag = .input ∧ ∃ label value m, v.Has (.field label value m) ∧ attrs = [.value value] ∧ e = fun s => .goes (m s)
  | .nothing, h | .art .., h => by cases h
  | .text .., h | .fact .., h | .cannot _, h | .go .., h | .send .., h => by cases h with | inside h => cases h
  | .field l v m, h => by cases h with | inside h => cases h with
    | left h => cases h with | inside h => cases h
    | right h => cases h with
      | here => exact ⟨rfl, l, v, m, .here _, rfl, rfl⟩
      | inside h => cases h
  | .sent .., h => by cases h with | inside h => cases h with
    | left h => cases h with | inside h => cases h
    | right h => cases h with | inside h => cases h
  | .box l v, h => by cases h with | inside h => obtain ⟨t, l, x, m, i, r⟩ := inputs h; exact ⟨t, l, x, m, .inside i, r⟩
  | .both a b, h => by cases h with
    | left h => obtain ⟨t, l, x, m, i, r⟩ := inputs h; exact ⟨t, l, x, m, .left i, r⟩
    | right h => obtain ⟨t, l, x, m, i, r⟩ := inputs h; exact ⟨t, l, x, m, .right i, r⟩

-- ---- A page while it runs

/-- What a page is, what the device knows, and what was sent and not gone on from, at some moment. -/
structure Page.Now (p : Page w) where
  model : p.Model
  state : w.State
  sent : Option w.Sends

def Page.begins (p : Page w) (s : w.State) : p.Now := ⟨p.start, s, none⟩
/-- The ledger changed. The page is where it was. -/
def Page.Now.told {p : Page w} (x : p.Now) (s : w.State) : p.Now := { x with state := s }
def Page.Now.doc {p : Page w} (x : p.Now) : Doc (Effect w.Sends p.Happens) := (p.screen x.model x.state x.sent).doc

/-- What comes next. Only what somebody does themselves takes the note on what they sent away. -/
def Page.does (p : Page w) (x : p.Now) : Effect w.Sends p.Happens → p.Now × Option w.Request
  | .goes m => (⟨p.next x.model m, x.state, none⟩, none)
  | .sends r => (⟨x.model, w.sending x.state r.2, some r⟩, some r.2)
  | .seen => (⟨p.after x.model, x.state, none⟩, none)

/-- What somebody can do with a document: press what listens to that, or type where that is listened to. **This is what the browser is trusted with.** -/
inductive Doc.Done {E : Type} (d : Doc E) : E → Prop
  | pressed {tag attrs e inside} : d.Has (.el tag attrs (.click e) inside) → Done d e
  | typed {tag attrs e inside} (s : String) : d.Has (.el tag attrs (.input e) inside) → Done d (e s)

/-- Any time that somebody spends with a page, with all that was sent, each with the moment before it. The ledger may change at any point, to anything. -/
inductive Page.Run (p : Page w) : p.Now → List (p.Now × w.Request) → p.Now → Prop
  | start (s : w.State) : Run p (p.begins s) [] (p.begins s)
  | told {a sent b} (s : w.State) : Run p a sent b → Run p a sent (b.told s)
  | done {a sent b e} : Run p a sent b → b.doc.Done e → Run p a (sent ++ ((p.does b e).2.map (b, ·)).toList) (p.does b e).1

/-- **Nothing is sent but by a press on a button that said so.** Whatever the page is, whatever was typed and pressed and however the ledger changed: for each request
    that was sent there was a button in the document at that moment, with the words of just this request on it, and it could be done as the ledger was. -/
theorem only_as_it_said {p : Page w} {a b : p.Now} {sent : List (p.Now × w.Request)} (run : p.Run a sent b) : ∀ x ∈ sent, ∃ act,
    x.1.doc.Has (.el .button [.class_ "send"] (.click (.sends (act, x.2))) (.text (w.words x.1.state x.2))) ∧ w.comesTo x.1.state act = some x.2 := by
  induction run with
  | start => intro x m; cases m
  | told _ _ ih => exact ih
  | @done a sent b e _ how ih =>
    intro x m
    rcases List.mem_append.mp m with m | m
    · exact ih x m
    · cases how with
      | typed s h =>
        obtain ⟨_, _, _, _, _, _, rfl⟩ := inputs h
        cases m
      | pressed h =>
        obtain ⟨rfl, _, _, rfl, rfl, ⟨_, _, _, rfl⟩ | ⟨r, i, rfl, rfl⟩ | ⟨_, _, _, _, _, rfl⟩⟩ := clicks h
        · cases m
        · simp only [Page.does, Option.map, Option.toList, List.mem_singleton] at m
          subst m
          obtain ⟨rfl, -, can⟩ := sends_what_it_says i
          exact ⟨r.1, h, can⟩
        · cases m

/-- **Pressing twice sends once.** Once a request was sent, nothing that anybody can do with the document sends another, however the ledger changes (`told` leaves
    `sent` as it is). First they have to go on themselves, and then the button says again what it does. -/
theorem no_second {p : Page w} {x : p.Now} {r : w.Sends} (was : x.sent = some r) {e : Effect w.Sends p.Happens} (h : x.doc.Done e) : (p.does x e).2 = none := by
  cases h with
  | typed s h => obtain ⟨_, _, _, _, _, _, rfl⟩ := inputs h; rfl
  | pressed h =>
    obtain ⟨_, _, _, _, _, ⟨_, _, _, rfl⟩ | ⟨q, i, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩⟩ := clicks h
    · rfl
    · have := (sends_what_it_says i).2.1; rw [was] at this; cases this
    · rfl
theorem Page.does_sent {p : Page w} {x : p.Now} {e : Effect w.Sends p.Happens} {r : w.Request} (h : (p.does x e).2 = some r) : ∃ a, (p.does x e).1.sent = some (a, r) := by
  cases e <;> cases h
  exact ⟨_, rfl⟩

end Page
