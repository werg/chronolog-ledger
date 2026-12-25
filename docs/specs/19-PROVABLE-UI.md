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

## What runs

1. `leanexport` writes the terms. The proof checker reads them, and `translate` makes JavaScript of the same ones: one module for the page's Worker, one for the reducer.
2. The Worker has the app, the state and the key. The tab has the components. It gets a tree of names and plain values, and sends back events.
3. An event counts if `acts` allows it for what is there now, with the same words as for what the tab showed when it happened.
4. A command goes into the log only from there.

## What is trusted

The checker and the translation; the components, for their descriptions; the browser; and that the device tells the app what the log says. Native versions of list and text functions are
compared with Lean's own definitions in tests.

## Steps

1. The core, rules and theorems (`formal/ui`).
2. Conversion of values by the types in the export, and TypeScript types for components from the same.
3. The device's part and the renderer (`packages/ui`), over React Aria Components.
4. Rules as a reducer.
5. The catalogue, each component with its browser test.
6. An app with all of it on a real log.
7. A release that the log refuses without a checked proof.
8. The payment page of `formal/pages` on this, and `Page.lean` gone.
