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

variable {w : World} {M : Type}

def View.all (vs : List (View w M)) : View w M := vs.foldr .both .nothing
def Screen.all {R : Type} (vs : List (Screen R M)) : Screen R M := vs.foldr .both .nothing

def draw (s : w.State) : View w M → Screen w.Request M
  | .nothing => .nothing
  | .both a b => .both (draw s a) (draw s b)
  | .text t x => .text t x
  | .box l v => .box l (draw s v)
  | .art x y a => .art x y a
  | .go x m => .go x m
  | .field l v m => .field l v m
  | .fact t f => .fact t (w.shows s f)
  | .each l row => .all ((w.members s l).map fun k => draw s (row k))
  | .act a otherwise => match w.comesTo s a with
    | some r => .send (w.words s r) r
    | none => .cannot otherwise

/-- A page as its author writes it. It isn't told what the ledger says, only that somebody did something in it. -/
structure Page (w : World) where
  Model : Type
  Happens : Type
  start : Model
  next : Model → Happens → Model
  view : Model → View w Happens

/-- What is on the screen, whole. -/
def Page.screen (p : Page w) (m : p.Model) (s : w.State) : Screen w.Request p.Happens := draw s (p.view m)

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

/-- **Whatever is shown as a fact is one.** -/
theorem facts_true (s : w.State) {t : Tone} {x : String} : ∀ {v : View w M}, (draw s v).Has (.fact t x) → ∃ f, x = w.shows s f
  | .nothing, h | .text .., h | .art .., h | .go .., h | .field .., h => by cases h
  | .both a b, h => by cases h with
    | left h => exact facts_true s h
    | right h => exact facts_true s h
  | .box l v, h => by cases h with | inside h => exact facts_true s h
  | .fact t f, h => by cases h; exact ⟨f, rfl⟩
  | .each l row, h => by
    obtain ⟨_, m, h⟩ := Screen.has_all (by simp) (by simp) h
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp m
    exact facts_true s h
  | .act a o, h => by simp only [draw] at h; split at h <;> cases h

/-- **A button sends what stands on it**, and only what can be done as the ledger is. -/
theorem sends_what_it_says (s : w.State) {x : String} {r : w.Request} : ∀ {v : View w M}, (draw s v).Has (.send x r) → x = w.words s r ∧ ∃ a, w.comesTo s a = some r
  | .nothing, h | .text .., h | .art .., h | .go .., h | .field .., h | .fact .., h => by cases h
  | .both a b, h => by cases h with
    | left h => exact sends_what_it_says s h
    | right h => exact sends_what_it_says s h
  | .box l v, h => by cases h with | inside h => exact sends_what_it_says s h
  | .each l row, h => by
    obtain ⟨_, m, h⟩ := Screen.has_all (by simp) (by simp) h
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp m
    exact sends_what_it_says s h
  | .act a o, h => by
    simp only [draw] at h
    split at h
    · rename_i r' is; cases h; exact ⟨rfl, a, is⟩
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
  | .send .. | .cannot _ => .cannot ""

theorem own_all {R M : Type} (vs : List (Screen R M)) : (Screen.all vs).own = Screen.all (vs.map Screen.own) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [Screen.all, List.foldr, Screen.own, List.map] at ih ⊢; rw [ih]

/-- **Neither part gets into the other.** Whatever the ledger says, the page's own words, pictures and steps are the same, as long as the lists have the same
    members. So nothing that a page writes by itself can depend on an amount. -/
theorem apart {s t : w.State} (same : ∀ l, w.members s l = w.members t l) : ∀ v : View w M, (draw s v).own = (draw t v).own
  | .nothing | .text .. | .art .. | .go .. | .field .. | .fact .. => rfl
  | .both a b => by simp only [draw, Screen.own, apart same a, apart same b]
  | .box l v => by simp only [draw, Screen.own, apart same v]
  | .each l row => by
    simp only [draw, own_all, List.map_map, same]
    congr 1; exact List.map_congr_left fun k _ => apart same (row k)
  | .act a o => by simp only [draw]; split <;> split <;> rfl

-- ---- The document: every element, what is on it, and what listens there

/-- What comes of something that somebody does: the page goes on, or a request is sent. -/
inductive Effect (R M : Type)
  | goes (m : M)
  | sends (r : R)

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

inductive Doc.Has {E : Type} : Doc E → Doc E → Prop
  | here (x) : Has x x
  | left {x a b} : Has a x → Has (.both a b) x
  | right {x a b} : Has b x → Has (.both a b) x
  | inside {x t l h a} : Has a x → Has (.el t l h a) x

/-- **What a click does stands on the element**: a button of the page's own only goes on in the page, and one that sends has the request's words on it. -/
theorem clicks {tag : Tag} {attrs : List Attr} {e : Effect R M} {inside : Doc (Effect R M)} : ∀ {v : Screen R M}, v.doc.Has (.el tag attrs (.click e) inside) →
    tag = .button ∧ ((∃ s m, v.Has (.go s m) ∧ attrs = [.class_ "go"] ∧ inside = .text s ∧ e = .goes m) ∨ (∃ s r, v.Has (.send s r) ∧ attrs = [.class_ "send"] ∧ inside = .text s ∧ e = .sends r))
  | .nothing, h | .art .., h => by cases h
  | .text .., h | .fact .., h | .cannot _, h => by cases h with | inside h => cases h
  | .field .., h => by cases h with | inside h => cases h with
    | left h => cases h with | inside h => cases h
    | right h => cases h with | inside h => cases h
  | .go s m, h => by cases h with
    | here => exact ⟨rfl, .inl ⟨s, m, .here _, rfl, rfl, rfl⟩⟩
    | inside h => cases h
  | .send s r, h => by cases h with
    | here => exact ⟨rfl, .inr ⟨s, r, .here _, rfl, rfl, rfl⟩⟩
    | inside h => cases h
  | .box l v, h => by cases h with | inside h =>
    obtain ⟨t, ⟨s, m, i, r⟩ | ⟨s, q, i, r⟩⟩ := clicks h
    · exact ⟨t, .inl ⟨s, m, .inside i, r⟩⟩
    · exact ⟨t, .inr ⟨s, q, .inside i, r⟩⟩
  | .both a b, h => by
    cases h with
    | left h =>
      obtain ⟨t, ⟨s, m, i, r⟩ | ⟨s, q, i, r⟩⟩ := clicks h
      · exact ⟨t, .inl ⟨s, m, .left i, r⟩⟩
      · exact ⟨t, .inr ⟨s, q, .left i, r⟩⟩
    | right h =>
      obtain ⟨t, ⟨s, m, i, r⟩ | ⟨s, q, i, r⟩⟩ := clicks h
      · exact ⟨t, .inl ⟨s, m, .right i, r⟩⟩
      · exact ⟨t, .inr ⟨s, q, .right i, r⟩⟩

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
  | .box l v, h => by cases h with | inside h => obtain ⟨t, l, x, m, i, r⟩ := inputs h; exact ⟨t, l, x, m, .inside i, r⟩
  | .both a b, h => by cases h with
    | left h => obtain ⟨t, l, x, m, i, r⟩ := inputs h; exact ⟨t, l, x, m, .left i, r⟩
    | right h => obtain ⟨t, l, x, m, i, r⟩ := inputs h; exact ⟨t, l, x, m, .right i, r⟩

-- ---- A page while it runs

/-- What a page is and what the device knows, at some moment. -/
structure Page.Now (p : Page w) where
  model : p.Model
  state : w.State

def Page.Now.doc {p : Page w} (x : p.Now) : Doc (Effect w.Request p.Happens) := (p.screen x.model x.state).doc

def Page.does (p : Page w) (x : p.Now) : Effect w.Request p.Happens → p.Now × Option w.Request
  | .goes m => ({ x with model := p.next x.model m }, none)
  | .sends r => (x, some r)

/-- What somebody can do with a document: press what listens to that, or type where that is listened to. **This is what the browser is trusted with.** -/
inductive Doc.Done {E : Type} (d : Doc E) : E → Prop
  | pressed {tag attrs e inside} : d.Has (.el tag attrs (.click e) inside) → Done d e
  | typed {tag attrs e inside} (s : String) : d.Has (.el tag attrs (.input e) inside) → Done d (e s)

/-- Any time that somebody spends with a page, with all that was sent, each with the moment before it. The ledger may change at any point, to anything. -/
inductive Page.Run (p : Page w) : p.Now → List (p.Now × w.Request) → p.Now → Prop
  | start (s : w.State) : Run p ⟨p.start, s⟩ [] ⟨p.start, s⟩
  | told {a sent b} (s : w.State) : Run p a sent b → Run p a sent { b with state := s }
  | done {a sent b e} : Run p a sent b → b.doc.Done e → Run p a (sent ++ ((p.does b e).2.map (b, ·)).toList) (p.does b e).1

/-- **Nothing is sent but by a press on a button that said so.** Whatever the page is, whatever was typed and pressed and however the ledger changed: for each request
    that was sent there was a button in the document at that moment, with the words of just this request on it, and it could be done as the ledger was. -/
theorem only_as_it_said {p : Page w} {a b : p.Now} {sent : List (p.Now × w.Request)} (run : p.Run a sent b) : ∀ x ∈ sent,
    x.1.doc.Has (.el .button [.class_ "send"] (.click (.sends x.2)) (.text (w.words x.1.state x.2))) ∧ ∃ act, w.comesTo x.1.state act = some x.2 := by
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
        obtain ⟨rfl, ⟨_, _, _, _, _, rfl⟩ | ⟨words, r, i, rfl, rfl, rfl⟩⟩ := clicks h
        · cases m
        · simp only [Page.does, Option.map, Option.toList, List.mem_singleton] at m
          subst m
          obtain ⟨rfl, can⟩ := sends_what_it_says _ i
          exact ⟨h, can⟩

end Page
