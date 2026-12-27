# Apps with proofs

An app is written in Lean, with the elements of Material UI and a few other libraries. The owner of a log says once what each command means, in words, and a Guard beside the device's key
lets a command through only if just these words stood where somebody acted. That holds for every app, proved or not. What an author proves is what their app does over time. What all this
trusts: [Spec 19](../../docs/specs/19-PROVABLE-UI.md).

`Board.lean` is a whole app over a topic of its own, `Tasks.lean` a page with it, and `Stars.lean` the smallest one. [`../pay/Pay.lean`](../pay/Pay.lean) and [`../pay/Account.lean`](../pay/Account.lean) are over a ledger, where the device's key
signs what the app sends. [`../pay/Money.lean`](../pay/Money.lean) is over a ledger and a topic at once: a page with money of its own, which passkeys pay. Within a daily limit that a passkey set, this device pays alone ([`../pay/Pocket.lean`](../pay/Pocket.lean)). What its owner does to the page itself is in [`../pay/Keeper.lean`](../pay/Keeper.lean), of which `Owner.lean` fits any app over a log: people and their roles (`Members.lean`), invitations (`Invites.lean`) and new versions of the app (`Releases.lean`). `Gallery.lean` has nearly every element.

## A module

A module `Board` has these names:

| Name | What it is | Whose it is |
|---|---|---|
| `Board.rules` | `Rules`: the state, the commands, what they do (`apply`) and what they mean (`means`). Or `Signed`: `means`, and which bytes a command is, for a program of another kind. Or `Together`: one of each, and `Acts`, what an owner does to the log itself | the log's owner's |
| `Board.same_effect` | The proof of `rules.SameEffect`: the same words always do the same. `ui spec` doesn't go on without it | the log's owner's |
| `Board.promise` | A law over everything that an app sends, links to and shows pictures of, from its start on (`HistoryLaw`) | the log's owner's |
| `Board.app` | The model, the view, and what comes of each event | the author's, new in each release |
| `Board.keeps` | The proof of `app.KeepsHistory promise` | the author's, new in each release |

For `Together`, `App.together` makes one app of three, and what is proved of each holds for the whole (`App.together_did`, `App.Quiet.together`).

An app over a topic gets its owner's acts (people and roles, invitations, new versions) under it so, as `Tasks.lean` does with `Board`:

```lean
def rules : Together := Owner.beside Board.rules
theorem same_effect : rules.SameEffect := Owner.beside_same_effect Board.same_effect
def app : App rules := Owner.under Board.app
def promise : HistoryLaw rules := quiet rules
theorem keeps : app.KeepsHistory promise := (Owner.under_silent Board.silent).keeps
```

Only an administrator sees them. `Owner.under_did` says that nothing of that part writes to the topic. On a page with money they are in `Keeper`.

State and commands are plain data: structures, inductive types, lists, options, numbers, texts and bytes, without functions or proofs in them.

`means` gives a `Sentence`, or nothing if the command can't be sent now. Its `kind` says where it may stand:

| Kind | Where | What has to be read there |
|---|---|---|
| `action` | A button, or what is dragged and where to | The title |
| `input` | A control that sends what is set | Its label and what it is set to |
| `form` | A form | The title, each field with what is in it, and the button |
| `sheet` | The Guard's own sheet, over the page | All of it. An app asks for it from any button (`sendSheet`), and the Guard puts it up by itself for what the owner wants there |

A name in a sentence says who gave it (`NameSource`), since anybody can call themselves "Ada". A command also has in it what somebody saw (`remove (key) (title)`), and `apply` refuses it if that is no longer so.

## Views

JSX, as in React, with the properties that the libraries have. `{.each xs key f}`, `{.when b x}` and `match` stand where JavaScript has `map`, `&&` and `? :`.

```lean
<Button variant="contained" send={Command.mk m.chosen} after={.cleared}>{words m.chosen}</Button>
```

`onClick`, `onChange` and the like make an event for the app's own `next`. `send`, `sendForm` and `sendSheet` hand a command to the Guard, and the words on such a button are the owner's, whatever the app
writes there. `<Img cas={hash} alt="…"/>` shows public content of the log; no other address is ever asked for a picture.

What there is stands in `Ui/elements.json`. `pnpm ui elements` makes it of the types of the installed libraries (`packages/ui/src/elements.ts`), and that is how another library comes in: by its types, and without a
component written by hand. The libraries themselves are trusted. What they may be given isn't: no `dangerouslySetInnerHTML`, no functions, no addresses.

## From the file to a page

```sh
pnpm ui try Board Tasks    # two people's screens side by side, proved or not. Open the address that it says
pnpm ui spec Board         # what a log asks of each release: the owner makes it, whenever the rules, the promise or the libraries change
pnpm ui release Board      # the app with its proof, held to that spec
pnpm ui page Board <folder>   # a page for Tendriller. It has the rules, the spec and the release in it, and no code
```

The files are in `out/`. On a log without Tendriller, once: `bindRules(app, 'tasks', makeApp(program, 'Board').reducer)` for an app with `Rules`, and `bindReleases(app, 'releases', await checkers(), spec)`. Then each
version is `release(app, 'releases', id, file)`, by whoever has the capability `publisher`.

Two kernels that share no code have to take the proofs, on the log as on this computer: nanoda in `lean-program.wasm` and con-ron in `lean-second.wasm`. What a spec pins, con-ron looks at when the spec is made.

An app needn't be the log's own. Whoever may write offers another one over the same rules (`offer`), and the page lists it. `chosen` has the device of whoever picks it check it (`verifyAlternativeUi`), and runs it with the same Guard. It holds the app to as many specs as the device has: the
log's, and one for each law that its user asks for beside it. Such a law is a theorem of the app's module: `pnpm ui spec AgentControl always_can_stop` makes its spec, and `pnpm ui release AgentControl always_can_stop` a release that has both proofs. In a page somebody adds such a law from its file, under *The app of this page*, and their device then holds every app there to it (Spec 21 §2).

Lean's `String.toNat?`, `String.contains` and a few others can't be computed on a device. `pnpm ui take` says so.

## Proofs

- `KeepsHistory` goes by induction over `Guard.Run`. If the law is about each moment by itself, all cases come down to one lemma about the view (`view_quiet` in `Stars.lean`).
- `simp [ui, View.when, View.each]` works out what a view links to, fetches or lets somebody do. `shown [view, …]` proves that somebody can do a certain thing with it.
- For `SameEffect` the words have to tell one command from another. `Pay.amount_inj` and `Pay.amount_then` read an amount back from a text.
- `Guard.always_means`, `Guard.always_read` and `Guard.on_the_log` are there for every app. `OnLedger.Writes.most` ([`../pay/OnLedger.lean`](../pay/OnLedger.lean)) bounds what all that was sent can take from somebody on a ledger.

`Checks.lean` has examples that must be refused, and what every theorem rests on: Lean's own three axioms.

## Tests

`pnpm ui all` makes what the tests read. `packages/ui/test/{board,gallery,pay,passkey,apart}.ts` run in Chromium, Firefox and WebKit. In a test without a browser, `Trial` (`@chronolog-ledger/ui/testing`) acts as a tab does.
