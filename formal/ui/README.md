# Apps with proofs

An app is written in Lean. Its screen is made of the components of a catalogue (`Ui/Catalogue.lean`), and what each command means is promised and proved. A log takes a release only with that
proof, and every device runs the terms that the log's checker read. What this proves and what it trusts: [Spec 19](../../docs/specs/19-PROVABLE-UI.md).

`Board.lean` here is a whole app over a topic of its own. [`../pay/Pay.lean`](../pay/Pay.lean) is one over a ledger, where the device's key signs what the app sends.
`Stars.lean` is the smallest.

## A module

A module `Board` has these names:

| Name | What it is | Whose it is |
|---|---|---|
| `Board.rules` | `Rules`: the state, the commands and what they do. Or `Signed`: which bytes a command is, for a program of another kind | the log's owner's |
| `Board.promise` | What each command means: of what the device knows, what is on the screen, and the words on what somebody acted on | the log's owner's |
| `Board.app` | The model, the view, and what comes of each event | the author's, new in each release |
| `Board.keeps` | The proof of `app.Keeps promise` | the author's, new in each release |

State and commands are plain data: structures, inductive types, lists, options, numbers, texts and bytes, without functions or proofs in them.

## From the file to a page

```sh
pnpm ui try Board Tasks    # two people's screens side by side, proved or not. Open the address that it says
pnpm ui spec Board         # what a log asks of each release: the owner makes it, whenever the rules, the promise or the libraries change
pnpm ui release Board      # the app with its proof, held to that spec
```

The files are in `out/`. On the log, once: `bindRules(app, 'tasks', makeApp(program, 'Board').reducer)` for an app with `Rules`, and `bindReleases(app, 'releases', await checker(), spec)`. Then each
version is `release(app, 'releases', id, file)`, by whoever has the capability `publisher`. `pnpm ui page Board <folder>` makes a Tendriller page of it: the folder has the rules, the spec and the release, and no code. What it publishes stays
the same when a new version comes.

## Libraries

`pnpm ui try Board Tasks --material` draws the same app with Material UI. The proof doesn't change, since it is about the components' descriptions.

To add a component, describe it in `Ui/Catalogue.lean` and draw it in `packages/ui/src/web` for each library, with a case in `packages/ui/test/parts.ts`. To add a library, name what may be used of it in
`TRUSTED` (`packages/ui/src/boundary.ts`), and write a file as `web/material.tsx`. What opens over the page or keeps the focus has to be all of one library. `boundary.test.ts` says where a component's
code does more than it may.

Lean's `String.toNat?` and a few others can't be translated. `pnpm ui take` says so.

## Proving `keeps`

The proof goes through everything that somebody can do with the screen.

- `parts [view, …] at did` takes the view apart: one case for each component. `rcases` then gives the event `ev`, that the component allows it, `a`, and what comes of it, `o`.
- Most cases send nothing: `cases ev <;> cases o <;> cases sent`.
- For a button that sends, `Ui.on_some a` says that it was enabled and which words stood on it.
- `shown [view, …]` proves that words are somewhere on the screen.

An app that breaks its promise has no such proof. `Checks.lean` has two, with the proofs that they can't be proved.
