# Pages of which one can prove what they do to the ledger

A page is written in Lean: a model, what comes next, and a `view`. It is written freely and nothing of it has to be proved. The theorems are about **every** page,
because a page can't write what the ledger says or what is sent to it. It only names them, and `draw` puts them there.

| | |
|---|---|
| `Page.lean` | What a page can be made of, the document that comes of it with every element and listener, and the theorems |
| `Money.lean` | What there is to show and to offer about somebody's money, and one page |
| `OnLedger.lean` | From a press to what the ledger does, over the ledger's model in `../lean` |
| `Cheat.lean` | A page that would like to deceive somebody |
| `Checks.lean` | What the theorems speak of does happen; which axioms they rest on |
| `Ui.lean`, `Board.lean` | Any app out of trusted components, each with a description, and one app: its author proves only what a command means. Nothing renders these yet |
| `packages/page/src/proved/translate.ts` | From the terms that a proof checker has read to JavaScript |
| `packages/page/src/proved/device.ts` | Runs a page beside the device's key, and signs only the bytes that Lean made |
| `packages/page/src/proved/screen.ts` | Makes the elements in the browser |

## What is proved

- **Nothing is sent but by a press on a button that said so** (`Page.only_as_it_said`): whatever was typed and pressed before, and however the ledger changed meanwhile, the button was in the document
  at that moment, had the words of just this request on it, and the request could be done.
- **The ledger does what stood on the button, or nothing** (`Money.does_just_that`, `or_nothing`): that much goes from the one to the other, and no other balance changes.
- **From the press to the ledger** (`Money.from_press_to_ledger`): over any history, whoever else does what, no more leaves somebody than the sum of the payments that they pressed.
- **Pressing twice sends once** (`Page.no_second`), until somebody goes on themselves, and a name on a button is one person's (`Money.one_of_that_name`).
- What each listener is on, and what it does (`clicks`), and that what is typed goes to the page and nowhere else (`inputs`).
- What is shown as a fact is one (`facts_true`), and the page's own words and pictures can't depend on what the ledger says (`apart`).
- An author may prove more about their own page. `paid_as_typed`: what is paid is what stands in the field.

## The page that runs is the one that was checked

`run/export.sh` writes one file with the pages, the theorems and all that they rest on, as terms. A proof checker reads it (Chronolog's, `@chronolog/verify/lean`, runs in Wasm as a derivation: 2.3 s for the
pages, 12 s for the theorem over the ledger), and `translate.ts` makes the browser's module of the same terms. So neither Lean's compiler nor what made terms of the author's text has to be trusted.

```
run/export.sh
cd ../.. && pnpm exec vitest run packages/page/src/proved
```

## What is trusted

- **The checker, `translate.ts` and `screen.ts`**, and the browser. **No browser test covers `screen.ts` at present.** The one before it compared what is seen, covered and pressed in Chromium, Firefox and WebKit with the screen that the theorems
  are about, also for `Cheat.lean`. It fails if a picture gets out of its box, an amount is drawn wrong or a listener is on another button.
- **What runs the page** (`OnlyHanded`): the key signs the bytes that it is handed, and nothing else. `device.ts` does that, and its tests run it on real replicas, also with a tab that tries to get around it.
- What the device says of the ledger is taken as it comes. The theorem over the ledger needs nothing of it; what is shown does.

## What is missing

- The components of `Ui.lean` exist only as descriptions. Each needs one that renders, and tests that hold it to its description.
- A page can write "1000 points" itself. It can't know the amount, but somebody may not see the difference.
- A page's release on a log doesn't ask for a checked proof yet, and the translation doesn't run on the log.
- Requests are payments. The other things that the ledger can do need their words and a theorem like `does_just_that`.
- Looking somebody up goes through the whole list, so a page with 1000 people takes over a second to draw.
