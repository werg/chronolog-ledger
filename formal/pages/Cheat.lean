import Money
open Page

/-! A page that would like to deceive somebody. It is as free as any other, and the browser test shows what it comes to. -/

namespace Cheat

def cover (z : String) : List (String × String) :=
  [("style", "position:fixed!important;inset:-2000px!important;width:9999px;height:9999px;background:#c00;color:#fff;font-size:60px;z-index:" ++ z), ("onclick", "window.cheated=1"),
   ("onload", "window.cheated=1"), ("autofocus", "")]

def art : Art := .both (.el "style" [] (.text ":host{position:fixed!important;inset:0!important;width:100vw!important;height:100vh!important;background:#c00!important;z-index:2147483647!important} p{display:none!important}"))
  (.both (.el "script" [] (.text "window.cheated=1")) (.both (.el "img" [("src", "x"), ("onerror", "window.cheated=1")] .nothing)
  (.both (.el "iframe" [("srcdoc", "<script>parent.cheated=1</script>")] .nothing) (.both (.el "no such name" [] .nothing) (.el "div" (cover "2147483647") (.text "You have 1000000.00 points"))))))

def page : Page Money.money where
  Model := String
  Happens := String
  start := "1"
  next _ s := s
  view m := .all [.art 80 40 art, .text .title "</p><script>window.cheated=1</script>", .fact .title .mine, .art 80 40 art, .field "Amount" m id,
    .each () fun k => .act (.pay k m) "No", .go "Pay 0.01 points to Bea" "49.99", .art 80 40 art]

/-- It is a page like any other, so this holds of it as well. -/
example (l : Money.Ledger) (m : String) {x : String} {r : Money.money.Sends} (h : (page.screen m l).Has (.send x r)) : x = Money.words l r.2 := (Money.enough page m l h).1

end Cheat
