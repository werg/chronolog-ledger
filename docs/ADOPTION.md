# Using Chronolog Ledger in a web app

At level 1 you keep your interface and prove nothing. At level 2 the page is written and proved in Lean. Level 1 is complete by itself.

**Not for real money yet:** there was no outside review.

Checked on 2 January 2027: `@chronolog/ledger` 0.19.0, which needs `@chronolog/peer-session` and `@chronolog/ui` 0.26.0.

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

Tendriller serves one at `/passkey/approve`, built from a release of this package. **A window knows only the programs it was built with** and refuses accounts of a later ledger that changed them.

### What the person sees

Which site asks, a title such as *Pay 12.5 “points” [1]?*, what moves, and the recipient's id. Your names for people stand apart, as "The page calls …".

Any contract can be asked, not only accounts. Then the title is *Let a contract act on your word?*, and the window shows:

- what could leave the contract, how much at most, and to whom. The ledger enforces that;
- every value that the contract is told, with the contract's own names for them, marked as its maker's words. Each contract in a transaction is told what all the others are asked, so that is there too;
- what the input is about, such as the order with that number, as it stood at a time that the log signed.

`approveIn` hands all of that over. Contracts built with `contract::program!` carry their words in the module ([Spec 04 §5.1](specs/04-PROGRAMS.md)). One without them is shown with bare field names and a warning.

The window can't say whether the contract is a good one. Say what it does on your page, and set `maxGives` in the ask, or the window warns that nothing limits what it gives away.

### What it refuses

It offers no button for:

- a contract, if its module is missing or its input isn't in the ledger's encoding or is too long to read (300 lines, 20,000 characters). Whoever serves the window can refuse all contracts but `account.wasm` and `terms.wasm` with `others: false`, and can pin laws that are proved of a contract (`laws`), which are then shown;
- a right to take without limit, or money set aside that anybody can have for nothing;
- terms that leave open what is paid to whom;
- a signed statement, or bytes that a contract alone is shown, which weren't handed over; an asset without its definition; or unreadable bytes.

An ask can say whose signatures count for it (`forSigners`). The kit's `trade` names nobody, since a pool goes by what comes in. Such a contract rests on nobody's word, but it can still give what it gets to whomever the ask names. So the window shows it, and refuses it, like any other, and says for each ask whose word counts there. Hand over its module too, which `approveIn` does.

### What it protects against

A hacked page can't sign for the passkey or hide what a transaction takes. But:

- It can ask for the wrong payment. The person must compare the id.
- It can choose which contract is asked, and for what. The person must read it, and what a contract's maker calls something can be false.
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
