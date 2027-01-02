# Apps over a ledger

Written and proved in Lean with [`@chronolog/ui`](https://github.com/werg/chronolog/blob/main/packages/ui/README.md), whose README says how to write one. What is proved of them is in [Spec 19](../../docs/specs/19-PROVABLE-UI.md).

| App | What it is |
|---|---|
| `Pay.lean` | paying somebody. The smallest one over a ledger |
| `Account.lean` | paying, offering, letting somebody take, and ending either |
| `Wallet.lean` | the same over all ledgers that somebody has, each under its name |
| `Pool.lean` | a pool of two assets (`market.wasm`). Whoever has a share can always leave |
| `Shared.lean` | an account that several people decide about (`account.wasm`) |
| `AgentControl.lean` | an agent's purse, for whoever owns it (`agent.wasm`) |
| `Money.lean` | a page with money of its own, which passkeys pay: over a ledger and a topic at once. Within a daily limit that a passkey set, this device pays alone, by a right in the account (`Pocket.lean`). `People.lean` has who is paid at which key, `Keeper.lean` what the owner does to the page, `Begin.lean` how the ledger begins |

Each app says why something can't be sent (`why`), and proves that it always does (`explained`). `UiKit.lean` has what they share: how amounts are written and typed (a comma with one or two digits after it is a decimal comma, and what can be read in two ways is refused), their fields, and the reasons that several give.

What somebody has lies in their account (`account.wasm`), and `Person.lean` says for all the apps what it is told. `OnLedger.lean` says over the model of the ledger what a press comes to, `Finality.lean` what an app may say about a payment that isn't final, and `PayChecks.lean` applies the theorems.

```sh
pnpm ui try Pay        # two people's screens over a ledger. Open the address that it says
pnpm ui all            # what the tests read: program, spec and release of each app, in out/
```

In browsers: `packages/page/test/pay.ts`, `passkey.ts` and `fallback.ts`, with `chromium`, `firefox` or `webkit`.
