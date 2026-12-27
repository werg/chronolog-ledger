# 19 · Provable interfaces

Status: built, but for what this table names. How to write an app is in [`formal/ui/README.md`](../../formal/ui/README.md).

| Part | Built | Not built |
|---|---|---|
| Words and Guard (§1–§3) | `means` with who gave a name; the four sending places; what has to be read there, decided by a proved function (`Ui/Read.lean`); the Guard beside the key, with its answers put together by a module that is proved in Rattle (`guard.wasm`); an app's own Worker without an origin, and an end for one that hangs (`packages/ui/src/apart.ts`); checks of the hand, covering, contrast and dwell in three browsers (`web/seen.ts`); zero-library plain HTML Fallback Display (`web/fallback.tsx`) with automatic crash/chunk failover (`LibraryErrorBoundary`) and `?fallback=1` safe mode | Tendriller's own window for devices and people does what it does without the Guard; a verified page does it with the Guard, if its app has a log part (`Money`) |
| Same words, same effect (§2) | Proved for every app (`Board`, `Tasks`, `Pay`, `Account`, `Pool`, `Stars`, `RadixStars`, `People`, `Money`, `AgentControl`, `Shared`), and `ui spec` refuses an owner without it | |
| Ledger (§4) | Bare keys and passkey approval window (`c120bc2`, `405736b`): paying, offering, letting somebody take, taking back (`formal/pay`), liquidity pools (`Pool.lean` over `market.wasm` with unconditional `always_can_leave`), an agent's purse (`AgentControl.lean` over `agent.wasm`), and an account that several people decide about (`Shared.lean` over `account.wasm`: whoever agrees can take it back while it waits, `word_comes_back`), each with one theorem from the press to the ledger over any history (`OnLedger.lean`); one `review` in Rust and Lean, held together by tests. A verified Tendriller page with money of its own (`Money`): its owner begins the currency on a sheet, each transaction is signed by a passkey in the approval window. Up to so much a day a device pays by itself (`Pocket`), out of an account of the passkey's alone (`account.wasm`) by a right in it: `device_reaches` says that its key signs nothing else, and the account's program lets no more go in a day whatever it signs (`never_more_in_a_period`). The page takes an account for somebody's only if its members gave every right in it (`agreed`), as anybody can begin one for others | |
| Laws over histories (§5) | Whole traces, `CanSend`, no leaks through links and pictures, and finality/dispute laws (`Finality.lean`: `TruthfulFinality` S2, `LoudDispute` S3, `LoudChange` for a change of the rules that waits, `HaltedOnDispute` S3 wired to `LedgerSession.dispute()`); proved for the apps that are here | |
| Libraries (§6) | Material UI (with charts and trees) and Radix UI (`@radix-ui/react-*` in `Ui/radix.json`, lazy-loaded, showcased in `RadixStars.lean`), both by `.d.ts` generation; themes for light and dark; pictures from the log | |
| Other interfaces (§7) | Offering an app beside the page's own, and picking one, which one's device then checks, and holding every app of a page to laws of one's own ([Spec 21](21-ON-LOG-PLATFORM.md) §2); one app over a ledger, a topic and an owner's acts (`Ui.Together`); the Guard's sheet for any code that asks (`app.propose`) | More than one ledger in one app |
| Checkers (§8) | A log takes a release only if two kernels take its proofs that share no code: `lean-program` (nanoda) and `lean-second` (con-ron). A device does the same with an app from elsewhere, for as many specs as it holds it to. `ui spec` has con-ron look at all of Lean's library that the spec pins | |

## 1. What it is for, and the core inversion

A proof that "the right words stood *somewhere* on the screen" (`View.Says`) is too weak: a misleading app can ask *"Remove 'Old draft'?"* while mentioning another card elsewhere in the same dialog, and still delete the other card. And any omission in a hand-written per-command promise (such as leaving out which card a `Save` overwrites) silently weakens safety.

**The inversion: put the command in the view itself, let the renderer fill the sending place from the owner's `means`, and enforce that in a separate Guard beside the key.**

1. **The log's owner writes one function, `means`:** a structured sentence describing what each command does in a given state, **proved to tell the truth about what `apply` (or the ledger kernel) actually does**, with same words implying the same effect.
2. **A command carries the facts it relied on**, so if the log's state changes *after* the user clicked (e.g., Bob rewrites *"Old draft"* into *"Contract for Monday"* before Ann's delete arrives), the rules refuse the command instead of acting on the wrong thing.
3. **The renderer fills the sending place directly from `means`**, with nothing untrusted allowed inside it (no arbitrary images, no CSS-generated text, and no unpinned fonts—only validated theme fonts and pinned library icons), and a small **Guard Worker** beside the key checks the gesture and allows **at most one command per gesture**.
4. **Every app is therefore safe on command meaning for free**—even an unproved or newly styled one—and authors' proofs move to laws that no single-click check can establish: liveness (buttons and exits always work), truthful display of balances and finality, leak-freedom across commands, links, and image fetches, and multi-step history laws.

| Layer | Owns | Held to it by |
|---|---|---|
| **Owner (`Rules` / `Signed` + `means`)** | State, commands, preconditions, truthful structured `means` (including owner actions), and optional history laws | Owner's one-time proof that `means` describes the effect of `apply` / the ledger, and that same words mean the same effect |
| **Guard Worker (isolated, beside the key)** | Checking `means`, enforcing one gesture → at most one command, signing/submitting only checked commands | Small, isolated codebase; target for compilation with our proved **Rattle** fork down to Wasm bytes |
| **App Worker (isolated from tab and Guard)** | Running the app (`Model`, `view`, `next`), keeping untrusted/complex app computation out of both the tab and the Guard | Checked on the log (or device) by two kernels (§8) against the owner's history laws |
| **Tab (`screen.ts`, `seen.ts`)** | Drawing pinned library packs, filling sending places from `means`, checking real hand gestures and visibility/covering | `.d.ts`-generated library tables, targeted hostile browser tests in three browsers, Tendriller signed shell (`tendril verify`) |

## 2. The owner's words (`means`), preconditions, and the four sending places

For any `World`, the log's owner fixes:

```text
means : State → Command → Option Sentence
```

(`none` means the command cannot be sent in this state.)

- **Truthful and effect-determining, proved once:** injectivity alone is not enough—a swapped `means` that says *"Give 1 star"* for 5 stars would pass injectivity, and ledger transactions carry unique nonces (`once`) so two distinct commands can have the same visible meaning. Instead, the owner proves once that:
  1. `means s c = some w` accurately describes the **effect** of `apply s tx c` (or the ledger kernel), and
  2. **Same words, same effect:** if `means s c₁ = some w` and `means s c₂ = some w`, then `c₁` and `c₂` produce the same state effect (modulo non-semantic fields such as `once`).
- **Preconditions against post-click races:** the Guard only sees state up to the click. To prevent a concurrent write from changing the meaning of an in-flight command, a command carries the facts it relied on (chosen by the owner so harmless concurrent edits do not cause needless refusals), and `apply` or the ledger refuses the command if those facts no longer hold when it is applied.
- **Structured sentences for translations and icons:** `means` returns a **structured sentence** (typed parts + owner-approved wording templates per language, including accessible names for icon buttons), not a hardcoded English string. It normalizes or rejects Unicode control characters, Bidi/RTL overrides, zero-width characters, and confusable punctuation (`LOOKS_LIKE_OURS`).
- **Names carry their source (provenance, not collision-only suffixes):** adding a suffix only on collision fails when a stranger names themselves *"Alice"* and the real Alice is not listed. `means` always shows **who gave a name** (e.g., *your contacts*, *log directory*, *issuer-signed asset*, or *self-declared by `a1b2…`*).
- **Owner and administrative actions have `means` too** (`Acts`): the owner of a page with money begins it (`Begin`), and what is done to the page itself (`Owner`) fits any app with a log part: removing people and saying what they may do (`Members`), inviting by a link and taking that back (`Invites`), and letting in a new version of the app, **with it changed `means`** (`Releases`). All are commands with words of their own, through the same Guard, in the device's log and signed by its key. The same words do the same (`Owner.same_effect`), and only an administrator has any (`Owner.only_admin`). A person can be removed or given a role whatever they call themselves (`Members.anybody`, `Members.any_role`), but not by themselves, so an administrator stays (`Members.an_administrator_stays`). An invitation's sheet says that whoever has the link can join, and as what (`Invites.says_who`); the link is kept in the inviter's Worker and shown there, never in the log.
- **A new version waits** in the topic of the releases, handed in by anybody who may write. The owner's sheet has its number and that of its words, to compare with whoever made it (`Releases.says_which`), and says if the words change. Then the log checks its proof as with any release. If the words change, two topics are bound anew: the one of the releases to what they are held to, and the app's own to the reducer that the owner's device makes from the program that came out of the check. No other binding is part of a release, so an owner has no command for one. A proof of `same_effect` isn't in a release: `ui spec` asks for it where the version is made, and the number is what an owner compares. A version for another build of `Ui` is refused here and is bound from the command line.
- **Four sending places, so normal interfaces stay natural:**
  1. **Action trigger / drag pair** — a button (`"Pay 12.50 ku to Alice"`), icon button (accessible name + label), or drag-and-drop pair (`what` card onto `onto` lane).
  2. **Direct input** — a checkbox, switch, select, slider, or shared text editor, where what somebody sets *is* what is sent (its label and new value together are `means`).
  3. **Whole form** — a form whose title, visible fields, and submit button together express `means` (so saving edited card notes needs no extra confirmation dialog).
  4. **Guard-rendered Top-Layer confirmation sheet** — for complex, irreversible, high-stakes, or Tier-1 external-UI commands (laying a ledger row with full `RowTerms` and `form`, changing account guardians, or joining a pool). Triggering the app's clean button hands the candidate command to the Guard, which renders the structured `means` sheet in the browser's Top Layer (`showModal()` / Popover API).

## 3. Three-context isolation, the Guard, and what the browser checks

### Three separate contexts
1. **Tab (`screen.ts`, `seen.ts`):** only our signed renderer and pinned library packs run here—never app code.
2. **App Worker:** runs the app (`Model`, `view`, `next`), returning validated element trees and local updates to the tab quickly without sharing memory with the key or the Guard.
3. **Guard Worker:** lives apart from both the tab and the App Worker, holds the key (or scoped right) and the log write path (`serveApp`), and is the sole gate for commands.

### What the Guard enforces for every app
- **Exact rendering by construction, not containment:** the renderer fills each sending place directly from the Guard's `means`, and **nothing arbitrary may appear inside a sending place**—no app images, no CSS-generated text (`::before`/`::after` `content`), no untrusted/app-supplied fonts (only audited fonts from a pinned theme/Library Pack, plus pinned icon-pack symbols where appropriate), and no extra child text. This eliminates containment bypasses, CSS-text spoofing, and glyph-swapping fonts while keeping normal button/form typography and iconography intact.
- **One gesture, one command:** enforced by the Guard for every app, so no author has to prove it per app.
- **State consistency up to the click (plus preconditions after):** `means` at the current state must match `means` at the `drawn` state the user saw, and the command's relied-on facts guard against changes after signing (§2).

### What the browser checks (`seen.ts` + `screen.ts`)
- **Real hand gestures (`window.event`):** `seen.ts` keeps `window.event?.isTrusted` with genuine hand event types (`click`, `dblclick`, `keydown`, `keyup`, `pointerdown`, `pointerup`, `input`, `change`, `drop`, `paste`, `cut`, `compositionend`), which works reliably across Chromium, Firefox, and Safari—including when libraries like Material UI's `Select` and `Slider` pass cloned synthetic events to React handlers.
- **No `userActivation` fallback for commands:** `navigator.userActivation.isActive` is **never** accepted for any event that sends a command.
- **Position, clipping, and covering (closing `pointer-events: none`):** on the sending place, `seen.ts` checks bounding geometry, `checkVisibility`, ancestor `overflow: hidden | clip` rects, and multi-point `elementFromPoint` (corners and center of each text range rect). Because an opaque overlay with `pointer-events: none` slips past `elementFromPoint` in all three browsers, **`pointer-events: none` is forbidden in app styles (and disabled/overridden during the covering check)**. `IntersectionObserver v2` (`isVisible`) is used only as an extra where supported.
- **Scoped dwell window:** a sending place cannot fire during a brief stability window after **its own words or position** changed—never blocked by unrelated updates elsewhere on a live page—and **dragging is exempt**.
- **Contrast and font size:** checked once per theme, *and* enforced on the sending place itself (either by locking the sending place's own typography/color surface to validated theme tokens or by checking effective opacity, minimum font size, and contrast on that one element at click time).
- **Top Layer and modal masking:** Guard confirmation sheets render in the browser's Top Layer; in Lean (`Ui/Core.lean`), an open modal/drawer (`modal := true`, `shut := false`) masks background sibling views from `Says` and `Did`.
- **Zero-library Fallback Display (`web/fallback.tsx`):** if any component library throws during render (`LibraryErrorBoundary`), fails to load a lazy chunk, or is manually bypassed (`{ fallback: true }` / `?fallback=1`), `screen.ts` automatically fails over to a plain HTML renderer with working inputs, pickers, accessible move buttons, and Top-Layer Guard sheets — keeping every Guard check active with zero third-party UI dependencies so a broken library can never trap user funds or pool exits.

## 4. One meaning everywhere: Ledger, accounts, and contracts

- **What a signature speaks for (Spec 18 §6), built:** an ask can name the signers who speak to it (`forSigners`) and the most that it may give (`maxGives`). The kernel holds the program to both.
- **One review:** `reviewIntent` of the kit (`packages/kit/src/review.ts`). The approval window, the wallet and the page call it on the intent that is signed, and it alone also reads what accounts are asked. `review-parity` holds it to the Lean review, about which the theorems are (`Review.lean`, `Window.lean`), and to what the ledger then does. A second one in the ledger's module, which could not read accounts and which nobody but tests asked, was removed on 27 December 2026.
- **Each contract publishes its `means` once:** `account.wasm`, pools, vaults, and markets publish their structured `means` alongside their code/laws.
- **Unified signing — scoped Worker rights + passkey escalation:** real value lives in a passkey-controlled `account.wasm` multi-device account (Spec 13, Spec 18). A verified app's Guard Worker holds a **scoped, rate-limited `Right`** (daily/per-tx caps, specific assets) for frictionless everyday actions with bounded blast radius; any action exceeding that right—or any structural change (guardians, `waitMs` recovery rules, large transfers)—escalates to the cross-origin Passkey Approval Window showing the same `means`.
- **One theorem pattern from gesture to contract, for any app:** extend `from_press_to_ledger` (`formal/pay/OnLedger.lean`) in stages:
  1. Bare-key payments (built).
  2. Multi-device accounts (`account.wasm` Aeneas proof + `Window.lean`, surfacing "who can empty this account alone" warnings and recovery delays).
  3. Rows, offers, standing orders, escrows, and multi-lane purchases (Spec 17: exact `RowTerms`/`form`, worst-case multi-lane spend bounds, guaranteed `always_leave`).
  4. Pooled contracts and vaults (Aeneas and Rattle laws: deposit bounds, `my_share_keeps`, and an always-reachable UI path to `can_leave` / `wayOut` even after a strategy is convicted).
  5. Cross-log certified reads (`shows`, Spec 06) and multi-party cosigning (atomic swaps, committee votes).

## 5. What apps prove: laws over whole histories

Because the Guard already guarantees WYSIWYS command meaning and one-gesture-one-command for every app, an app's release proof is freed for **any theorem over an app's full `App.Run` history** (including relational theorems comparing two runs):

| Law class | What it proves |
|---|---|
| **Liveness / usability** | Essential actions always work: from any reachable state, a valid gesture sequence exists to cancel, withdraw an unbound row (`always_leave`), or exit a pool (`can_leave` / `wayOut`). |
| **Idempotency & protocol order** | Nothing is sent twice (`no_second`); terms/quotes are viewed at the current state before committing. |
| **Truthful display (Spec 18 S2 & S3)** | Displayed balances, rows, and finality come from authenticated `StateTree` proofs and finality cuts; reorgs and late refusals always converge the UI back to true log state. |
| **No leaks (2-run non-interference)** | Comparing two runs that differ only in a secret input, local draft, or private-domain datum proves that **public commands, outbound links, and CAS/image fetches** are identical (so which stored image an app loads cannot reveal a draft). |

**Epistemic UX without clutter:** no checkmark spam and no waiting for finality. Provisional results appear immediately; economic state is quiet when normal and final, clearly distinct while provisional or pending, and loud on an equivocation dispute or reorg. Technical trust-receipt details are computed from content hashes and shown only when asked.

## 6. Libraries, styling, and generated packs

- **JSX in Lean, zero app JS in the tab:** authors write views in Lean with React-style JSX (`formal/ui/Ui/Jsx.lean`) over generic `View.el` (`formal/ui/Ui/Core.lean`). Only our signed renderer (`screen.ts`) and pinned library packs run in the tab.
- **Libraries by generation (`elements.ts`):** each **Library Pack** is generated from the package's TypeScript `.d.ts` types into a hash-pinned `elements.json` table (plain props, slots, safe style schema, `opens`, `modal`, `known`, `place`, `typed`, gesture handlers), pinned in Chronolog CAS, and tested automatically in Chromium, Firefox, and WebKit—with targeted hostile tests covering covering, `pointer-events: none`, CSS text, contrast, and Accessibility Tree parity. Minimal hash-pinned glue (such as `extra.tsx`) is permitted only where a library requires render-props or hooks, held to the same tests.
- **Generated library tables (`elements.json` and `radix.json`):** Material UI (`@mui/material`, `@mui/x-charts`, `@mui/x-tree-view`), React Aria, CodeMirror, pinned vector `<Icon>`, and CAS `<Img>` live in `formal/ui/Ui/elements.json`; the second generated library — official Radix UI primitives (`@radix-ui/react-*` wrapped in `web/radix.tsx` and lazy-loaded only when used) — is generated by the same `.d.ts` extractor into `formal/ui/Ui/radix.json` and verified in `formal/ui/RadixStars.lean`.
- **Open styling, validated themes, icons, and CAS media** *(now enabled with covering, `pointer-events: none`, and CSS-text holes closed)*: apps declare WCAG AA light/dark themes (`UiTheme`, checked once on load for contrast, size, and pinned system font stacks), use rich safe `sx` styling (with `pointerEvents`, `content`, `position`, `zIndex`, `opacity`, and `transform` disallowed), use pinned `<Icon symbol="..." />` symbols, and render `<Img cas={hash} alt="..." />` fetched strictly from the log's public CAS via `app.picture` (served as `blob:` URLs with zero external network access).
- **Many skins, one proved brain:** any designer or agent can publish a new visual release—or switch library packs—over the same `rules`, `means`, and history laws.

## 7. Custom and alternative interfaces

Whoever relies on an interface brings their own pins (Spec 01). A log's `releases` topic names its default official app, but nothing requires a user to run only that app—or requires a UI author to hold `publisher` rights on a log or ledger.

- **Another app for the page:** whoever may write can offer one in the topic of the releases, and the page lists them (Spec 21 §2). The device of whoever picks one checks it with both kernels against the log's spec, and against that person's own laws, before it runs with the same Guard (`chosen`, `verifyAlternativeUi`). It needs no `publisher`, and other members' devices do nothing for it.
- **One app over several (`Ui.Together`, `App.together`):** a ledger, a topic and what an owner does to the log itself are one `World`, and three apps make one. Each command keeps the words of its own owner, the Guard's key signs only what goes to the ledger, and what is proved of a part holds for the whole (`App.together_did`, `App.Quiet.together`). More than one ledger, and reads from other logs (`shows`), are not built; for composite multi-contract ledger transactions, `means` is computed once over the whole `IntentBody` by canonical `crates/ledger` `review`.
- **Three-tier verification ladder for any custom or alternative UI:**

| Tier | What it is | What is checked, and by whom |
|---|---|---|
| **1 · Any custom/external UI** | Any stack (web app, native app, CLI), unproved | Every command passes through the **Guard's Top-Layer confirmation sheet** or the **cross-origin Passkey Approval Window** rendering canonical `means`, bounded by `account.wasm` scoped `Right`s. The UI cannot lie about what gets signed. |
| **2 · Alternative JSX-in-Lean UI (unproved)** | Written in JSX-in-Lean over a device-trusted Library Pack | Runs in the App Worker with zero app JS in the tab. Unlocks all four sending places filled from `means` and checked by Guard + `seen.ts` on the device; no `publisher` role or proof required. |
| **3 · Alternative JSX-in-Lean UI (proved)** | JSX-in-Lean with proofs over `App.Run` | Checked locally on the user's device (or in a log/registry) against the log's **and/or the user's own** whole-history laws: liveness/exits, S2/S3 display truth, `no_second`, and 2-run leak-freedom (commands, links, and image fetches). |

## 8. What a log asks of a release, and what is trusted

For a log's default app (or a curated UI registry topic), the owner pins: `rules` (or `Signed`), `means` (with its truthfulness and same-words-same-effect proofs), optional history laws, and the checker(s). A log may also pin recommended Library Pack hashes for its default release; for alternative UIs, the user's device decides which signed Library Packs it trusts (§7).

- **A release** carries the app, its proof of the owner's history laws (if any), and the pinned Library Pack hash it targets.
- **The log checks it** as two deterministic derivations. `lean-program.wasm` compares every pin and the statement, and has nanoda check the proofs. `lean-second.wasm` has con-ron check the same proofs: a kernel in Rust that follows con-leche, which is proved in Lean to take no proof of `False`. Both have to say yes. The second goes by the first for what a pinned name means, and by nobody for the proofs. A wrong proof gets in only if both kernels are wrong about it. Releases using new axioms beyond Lean's three, mismatched pinned names, or malformed pack references are refused.
- **Signed platform shell:** Tendriller signs the platform's document, renderer (`screen.ts`), App Worker host, Guard Worker, and pinned Library Pack bundles, verified with `tendril verify` (Tendriller `e330c5ea`). Strict CSP forbids inline scripts, `eval`, and external network fetches; the host refuses any app publication containing its own HTML or JS.

| Trusted for **command meaning** (`means`) | Additional trust for **history laws** |
|---|---|
| The browser and device; ML-DSA and SHA-256 | `translate.ts` running the app in the App Worker |
| The Guard Worker (small; target for our Rattle fork) | `lean-program.wasm` for what is asked, and that not both kernels take the same wrong proof |
| **How `means` runs:** for `Rules` topics, `translate.ts` running `means` (until `means` too is Rattle-compiled); for the ledger, the kit's `reviewIntent` (held to Lean's `Review.lean` by `review-parity`) | Authenticated `World` feeding `StateTree` / finality cuts from Chronolog |
| `screen.ts` + `seen.ts` (signed platform shell, `tendril verify`) and pinned Library Pack builds | |
| Owner's proofs that `means` matches `apply` / the ledger | |

*What no page can promise:* what another person's device signs without any page. For their entries the topic's rules and the ledger's kernel hold, not an app's laws.

## 9. What comes next

1. **Wallets:** the approval window with a passkey is there (`packages/page/src/approval.ts`). So is an app for accounts that several people share (`formal/pay/Shared.lean`): whoever agrees reads a sheet that their own app wrote anew from the payment, never the proposer's bytes, and can take their word back for as long as it waits, in a dispute too.
2. **A second generated library**, and with it a way for a log to say which build of a library a release is for.
3. **The rest of `reviewIntent` proved over its own TypeScript.** What an approval adds up is (`packages/kit/src/sums.ts`), with LemmaScript and Dafny over the text that runs: for each asset, what comes less what leaves over all lines of it (`net`), and that of the assets of all lines none is left out and none is there twice (`assetsOf`). Which lines an intent has, and whose they are, is still held to Lean's by tests (`review-parity`).
