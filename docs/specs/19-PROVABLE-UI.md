# 19 · Provable interfaces

An app's author writes in Lean what is on the screen, what comes of what somebody does there, and the rules of the log's topic. They prove what their commands mean. Everything that
makes an interface rich is in trusted components, each with a description in Lean, and an app is made of these and nothing else.

## What is said, and by whom

| | Says | Held to it by |
|---|---|---|
| **Component** (`Ui.Component`) | `shows`: the words that are to be seen. `acts`: for each event whether it can be, and the words on what somebody acted on | a browser test for each, and the device, which computes `acts` itself for every event |
| **App** (`Ui.App`) | `view`, `next` | theorems over any use of it (`App.meant`) |
| **Rules** (`Ui.Rules`) | `apply`: what an entry does to the topic's state | theorems over any log (`Rules.always`). The reducer that every device runs is translated from the same terms |

So a proof goes from the words on what somebody dragged, pressed or typed, over the entry, to the state that every device has.

## What a log asks of a release

An app's module has four names: `rules` and `promise`, which the log's owner fixes, and `app` and `keeps : app.Keeps promise`, which every release brings. The promise says what each
command means in terms of the state, the words on the screen and the words on what somebody acted on. It doesn't say how the app is made, so it stays when that changes.

- **The spec** (`ui spec Board`) is made of a reference export, all of which the kernel checks. It pins the statement of `keeps` and each declaration that isn't of the app's own module: the
  rules' types, the catalogue, Lean's library, and with that every name that the kernel or the translation knows. It pins `rules` and `promise` too. The checker and the spec together have
  one hash, which the binding of the releases topic names.
- **A release** (`ui release Board`) is an export of the app and its proof, without proofs of what the spec has pinned: 315 KB for the board, of 10.7 MB.
- **The log checks it** (`lean-program check`, Chronolog's `specs/lean/program`), as a derivation of the entry that hands it in. It refuses a release if a pinned name means something else, a
  name of `Ui.` is new, the statement is another, an axiom is used beyond Lean's three, or the kernel doesn't accept something. What comes out is the program as the kernel had it, written
  anew: 597 KB for the board. Nothing that runs is read from what the author sent. It takes about a second.
- **Each device makes its app of that program** (`released`). The page's own files have nothing of the app, so a release needs no new page. An open tab keeps the app that it has and is told
  that there is a newer one.

Whoever may hand in releases (`publisher`) can so change everything about an app but what its commands mean. A new promise, new rules, another library or version of Lean are a new spec, which
is the owner's to bind.

## What an app is about

`World` is what there is to know and what can be sent. There are two kinds:

- **`Rules`**, for a topic that does nothing but follow them. The topic's reducer is made of the same terms and decides on every device.
- **`Signed`**, for a program of another kind, such as a ledger. It says which bytes a command is, and the device's key signs these. `formal/pay` is an app of that kind. Its promise: just that
  payment stood on what somebody pressed, they have that much as far as is known, and the name says who gets it. `from_press_to_ledger`: for any app that keeps this, what leaves an account is
  at most the sum of what was sent so, whatever else happens on the ledger.

On the device a `World` (packages/ui/src/device.ts) says what the state is and takes the commands: `ofTopic` for the first kind, `ofLedger` (packages/page/src/app.ts) for a ledger.

## What runs

1. The Worker has the app, the state and the key. The tab has the components. It gets a tree of names and plain values, and sends back events.
2. An event counts if `acts` allows it for what is there now, with the same words as for what the tab showed when it happened.
3. A command goes into the log only from there.

## What is trusted

The kernel in the checker, and the translation to JavaScript; the components, for their descriptions; the browser; the page's Worker, which is Chronolog's and this package's code; and that the
device tells the app what the log says. Native versions of list and text functions are compared with Lean's own definitions in tests. Of the `World`, that
its state is what the log says.

**Only the app writes.** The tab's way to the Worker (`serveApp`) carries the app's own three calls and what a client reads when it connects. Code in the tab can't write to any topic, bind one,
bring files or change who is a member. It could still play an event that is possible on the screen, as if somebody had done it, so nothing but the renderer may run in the tab.
A topic bound with `approves` refuses what comes past the app at the log as well; Chronolog has this for reducers after 0.5.0.

*Open: Tendriller's own Worker serves its tab everything* (access `admin`), with its calls for members, access and releases beside those of the page. A proved page there needs a Worker that serves
it as `serveApp` does, a policy that lets no other script into the tab, and proved apps for what an owner does. Until then none of this holds of a Tendriller page.

*What no page can promise:* what another person's device signs. They hold their own key and can write without any page. For their entries the rules hold, and the ledger's, not the promise.

## Steps

1. The core, rules and theorems (`formal/ui`).
2. Conversion of values by the types in the export, and TypeScript types for components from the same.
3. The device's part and the renderer (`packages/ui`), over React Aria Components.
4. Rules as a reducer.
5. The catalogue, each component with its browser test.
6. An app with all of it on a real log.
7. A release that the log refuses without a checked proof.
8. An app over a ledger (`formal/pay`).
   *1 to 8 are done.*
