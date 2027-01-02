# Using Chronolog Ledger in a web app

At level 1 you keep your interface and prove nothing. At level 2 the page is written and proved in Lean. Level 1 is complete by itself.

**Not for real money yet:** there was no outside review.

Checked on 2 January 2027 against npm: `@chronolog/ledger` 0.17.0 and `@chronolog/ui` 0.26.0. That ledger needs `@chronolog/peer-session` and `@chronolog/ui` 0.22.6. The source here is on 0.26.0, and its next release will need that.

## Level 1: the approval window

Your page proposes a transaction and opens a window on another origin. The window shows what the signed bytes do, and signs with a passkey. Your page never gets the key.

### What you write

You need a Chronolog log with a ledger, where the device's key may write. Its session runs in a Worker, with `ledgerExtension({ accountProgram, termsProgram })` from `@chronolog/ledger/worker`. In the page:

```js
import { acting, ledgerClient, pay, personOf, principalId, RULES_KEY, toHex } from '@chronolog/ledger/page'
import { openApproval } from '@chronolog/peer-session/approval'
import { connectLogApplication } from '@chronolog/peer-session/log-service'

const WINDOW = { url: 'https://approve.example/' }
const session = await connectLogApplication(port)   // to your Worker
const ledger = ledgerClient(session)
const { creator } = await session.whoSigns()
const { accountProgram } = await ledger.status()
let me                                              // public: store it

connectButton.onclick = async () => {
  me = principalId((await openApproval(WINDOW).key(creator)).publicKey)
}
payButton.onclick = async () => {
  const approval = openApproval(WINDOW)             // first, in the click
  try {
    const { at } = personOf(accountProgram, me)
    const begun = await ledger.state(at, RULES_KEY) !== null
    const { id } = await ledger.propose(pay({
      from: acting(personOf(accountProgram, me, begun), { signers: [me] }),
      to: personOf(accountProgram, bea).at,         // Bea's principal
      resourceId: points, amount: 1250n,            // 12.50
    }))
    const sent = await ledger.approveIn(approval, id, me, { names: { [toHex(points)]: 'points' } })
    // "Paid" once (await ledger.fact(sent.factId)).lasts
  } finally { approval.close() }
}
```

Don't send `Cross-Origin-Opener-Policy: same-origin`: it cuts your page off from the window.

Serve the window on an origin where nothing else runs:

```js
import { serveApprovals } from '@chronolog/peer-session/approval-window'
import { transactionKind } from '@chronolog/ledger/approval'

serveApprovals({
  root: document.querySelector('main'), passkey: { rpId: location.hostname, name: 'Approvals' },
  kinds: [transactionKind({ accounts: [accountId], terms: [termsId] })], // ids of account.wasm, terms.wasm
})
```

Headers: [APPROVALS.md](https://github.com/werg/chronolog/blob/main/docs/APPROVALS.md#the-window). Passkeys belong to its hostname: choose that for good.

Tendriller serves one at `/passkey/approve`. **It knows only the programs of ledger 0.16.0 today** and refuses accounts of 0.17.0.

### What the person sees

Which site asks, a title such as *Pay 12.5 “points” [1]?*, what moves, and the recipient's id. Your names for people stand apart, as "The page calls …".

### What it refuses

It offers no button for:

- a contract that hears the signature and isn't `account.wasm` or `terms.wasm`, such as an agent's. A host can add one by pinning its laws (`laws`), if the transaction caps what it gives (`maxGives`);
- a right to take without limit, or money set aside that anybody can have for nothing;
- terms that leave open what is paid to whom;
- signed statements, rows of another log, an asset without its definition, or unreadable bytes.

A contract that doesn't hear the signature, such as a pool in the kit's `trade`, isn't refused. The window shows the money, not what the contract does. In ledger 0.17.0 such a contract could still act on an account's word, and so change something where the person holds a role; this is fixed in the source and not yet released.

### What it protects against

A hacked page can't sign for the passkey or hide what a transaction takes. But:

- It can ask for the wrong payment. The person must compare the id.
- Whoever serves the window could serve a false one.
- The page can spend its own key's money and any allowance.

## Level 2: a verified page

The log's owner writes what each command means, and buttons take their words from there. A Guard beside the key sends a command only if those words were readable where the person acted. The log takes a release only with its proof.

### What you write

From `Stars.lean`, which ships with `@chronolog/ui`:

```lean
def means (_ : State) (_ : Reader) (c : Command) : Option Sentence :=
  if 1 ≤ c.stars ∧ c.stars ≤ 5 then some ⟨.action, words c.stars, [], none⟩ else none
-- in the view:
<Button variant="contained" send={Command.mk m.chosen} after={.cleared}>{words m.chosen}</Button>
```

You also write `rules`, `app` and `promise`, and prove `same_effect` and `keeps`. After the [setup](https://github.com/werg/chronolog/blob/main/packages/ui/README.md):

```sh
npx chronolog-ui try Mine             # works before the proofs
npx chronolog-ui page Mine <folder>   # proves it, makes a Tendriller page
```

Match your host's `@chronolog/ui` version.

**With money:** `tendril page new club --template verified-money` is a finished app. Your own needs this repository: `formal/pay` isn't on npm.

### What the person sees

An ordinary page, with the Guard's own sheet for what binds them. Payments open the approval window, except within a daily limit that they allowed.

### What it protects against

It stops misleading buttons, covered words and double sends from one press. `promise` adds laws over time. But:

- You still trust the browser, host, libraries and the code around the Guard.
- No proof says that the owner's words are good, or that a reason beside a disabled button (`why`) is the right one.
- Others can write without your page. Only the log's rules bind them.

## From 1 to 2

1. Write your actions as `rules` and `means`, and prove `same_effect`.
2. Rebuild the interface in Lean. No JavaScript or HTML carries over.
3. Publish it as a new page.

**No tool moves a ledger.** A new page has its own log and new money.
