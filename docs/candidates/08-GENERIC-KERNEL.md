# 08: A Kernel Without Modules In It

**Status:** Design being implemented, 2026-12-22. Each rule moves to its owning spec (03, 04, 05) with the code that implements it; this file is removed once all have moved. Formats change without migration: no ledger is deployed.

**Problem.** Escrow is wired into the kernel in four places: the arbiter grant in `authorize`, the agreement view in the predicate context, the payout effect, and the built-in program. Every further module would need its own four. The kernel must offer general mechanisms and know no module.

## 1. Mechanisms

| # | Mechanism | Replaces |
| :-- | :-- | :-- |
| 1 | Signed statements | `SignedBilateralAgreement` and `agreementView` |
| 2 | Named capability uses | the `ReleaseCap` arbiter grant; the search for a matching `SpendCap` |
| 3 | Consumption effects | `payoutEffect` |
| 4 | Output allocation | "an escrow is the only input" |
| 5 | Programs table | the built-in `escrow_v1`; programs carried by every fact |
| 6 | Definitions at runtime | resources only from genesis |
| 7 | Unique units | `resource:nft_deferred` |
| 8 | Capability issue and delegation | capabilities only from genesis; `capability:delegation_deferred` |
| 9 | Accounts | picking coins and making change; `chronolog/accounts` |

### 1.1 Signed statements

`StatementCore { logId, domainId, authorityCutMs, typeId, signers, payload }`, with `signers` sorted and unique and `payload` canonical CBOR. The digest is domain-separated over the core, and each signer signs its 32 bytes. A fact carries statements; the intent names each by digest in `readOnlyRefs` (`kind: 'statement'`), so the transaction's signers commit to them. Stage 2 verifies every signature, the log, the domain and the authority cut. Predicates see `{ digest, typeId, signers, payload }`. An escrow agreement is one statement type; a vote, a quote or an attestation is another.

### 1.2 Named capability uses

The intent lists `capabilityUses`: `{ capRef, use }`, where `use` is `spend { inputIndex, resourceId }` or `act { inputIndex, amount }`. Mints and burns keep naming their capability in the delta. The kernel never searches for a capability: an input whose owner does not sign needs one `spend` use for each resource it holds, and an unneeded use is refused.

`ActCap { grantor, scope, targetObjectId?, boundDigest? }` replaces `ReleaseCap`. The kernel checks that the holder signs, the bounds, the grant records (§1.8), the target and the amount. Predicates see `{ grantor, holder, scope, targetObjectId, boundDigest, amount }` and decide what it is worth. For escrow, the arbiter named in the agreement signs, or someone holding an `ActCap` the arbiter granted does.

### 1.3 Consumption effects

Consuming an object guarded by a predicate writes one effect intention, slot `<objectId>:<version>`, topic `ledger.consumed`, with the transaction id, the object, its predicate, the redeemer and the outputs allocated to it. It is true by construction because the kernel writes it from the accepted transition. A module's kit decodes it, for example into "released to the seller". Intentions become the table `intentions` in the tables tree, so the state commitment covers them and the topic JSON stops growing (O7).

### 1.4 Output allocation

Each output has `allocatedTo`: the index of one predicate-guarded input, or null. A predicate judges the outputs allocated to its own input. Since an output has at most one, two guarded inputs can never both count the same payment. This is what makes several escrows, or a swap, safe in one transition. Predicates still see every output.

### 1.5 Programs table

The table `programs` maps a predicate ref to its canonical program. The genesis fills it; the binding's `programs` field says whether transitions may add to it (`open`) or not (`genesis`). A predicate whose program is not in the table is refused. A log therefore allows exactly the modules its owners chose, a program travels once, and a witness carries it as ordinary tree nodes.

### 1.6 Definitions at runtime

The intent may carry `definitions`. The issuer must sign, the resource id must match its preimage, and it must be new. The same transition may create the resource's first `MintCap` and `BurnCap`; no later one can. `fixed-genesis` becomes `fixed`: the defining transition mints the whole supply and no capability for it exists.

### 1.7 Unique units

A resource entry holds either an `amount` or a sorted, non-empty list of 32-byte `units`, by its definition's kind. For each resource and unit, the consumed and minted occurrences equal the created and burned ones, each at most one. The table `units` records every unit ever minted, so a burned unit can never be minted again.

### 1.8 Capability issue and delegation

- **Identity.** A capability is identified by its object id, which a successor keeps. `capId` and `revocationKey` go away.
- **Grant record.** The table `grants` holds one row per capability ever issued, by its object id: `{ limits, lineage, revoker, revoked, used, period, usedInPeriod }`. It is written when the capability is issued and never removed. The object says who holds a capability; the row says what is left of it. A use therefore reads the capability and never has to consume it, and two uses signed at the same time do not conflict.
- **Limits.** `limits { total, perTx, period: { lengthMs, amount } }`, each optional and fixed at issue. A use counts against the capability **and every ancestor in its lineage**, so an ancestor's limits bound everything under it, whatever its children say. All uses of one transition are summed per row before the check. `used` counts only against a `total`, and `usedInPeriod` only against a `period`: nobody can fill a counter that bounds nothing.
- **Period.** The period of a transition is `effectiveTimeMs / lengthMs`, rounded down. A use in an earlier period than the row's is refused (`capability:period_closed`), one in a later period starts a new count. The counter never goes back, so a spent period cannot be reopened by dating a fact earlier; dating ahead spends the next period's amount and closes this one. Around a boundary, within the finality window, a spender may choose between the two periods.
- **Issue.** A fresh output may carry a root capability only as follows: `SpendCap` and `ActCap` when the grantor signs; `MintCap` and `BurnCap` in the defining transition of their resources, which then share one issuer. A successor output carries the consumed capability unchanged.
- **Delegation.** The holder of a capability with `delegationDepth > 0` may issue a child of it in a fresh output, naming the parent as an input or a read-only reference. The child's scope, recipients, target and time bounds are no wider, its depth is smaller, and its `lineage` is the parent's followed by the parent's id. Its limits are its own: the parent's row is charged too.
- **Revocation.** The intent lists `revocations`, capability object ids. A signer must be the `revoker` of the id or of one of its ancestors: the grantor of a `SpendCap` or `ActCap`, the issuer of the resources of a `MintCap` or `BurnCap`, the delegating holder of a child (none when a predicate held the parent). It takes effect within the same transition, before any use, and covers everything under the id. The config's `revokedCaps` goes away.

### 1.9 Replay

A transition id is accepted once: stage 1 refuses an id the table `receipts` holds. Consuming an input no longer has to carry that, so a mint, a revocation or an account payment that consumes nothing cannot be replayed. Equal payments differ by `commandId`.

### 1.10 Accounts

The table `accounts` maps a principal and a fungible resource to a balance. There is nothing to open: an account exists while it holds something. Objects and accounts are two places for the same resources, and one conservation check covers both.

- **Out.** The intent lists `withdrawals { principalId, resourceId, amount }`, one for each account. The owner signs, or the intent names a `SpendCap` use, `withdraw { withdrawalIndex }`, which counts exactly the amount withdrawn. The balance must cover it before anything the same transition pays in.
- **In.** An output with identity `account` adds its resources to its owner's balances and leaves no object. Everything that applies to outputs applies to it: conservation, allocation, a `SpendCap`'s allowed recipients. Predicates see it as a fresh output owned by a principal, so a module written for objects, escrow for example, pays into accounts unchanged. Its `objectId` in `ledger.consumed` is empty, and a datum may not refer to it.
- **No conflicts.** A withdrawal names no version. Two payments signed at the same time from one account both apply if the balance covers both.
- **Keys** are principal then resource, so a principal's balances are one range of the tree, and one balance is proved by one path.
- **Predicates do not see withdrawals.** One that must bound what leaves accounts cannot be written yet. Accounts owned by a predicate, which a pooled L2 vault needs, are open too.

A hold is a kit module, not a kernel feature (`packages/kit/src/accounts.ts`): an object guarded by a predicate that until its expiry obeys the payee, and after it can only return to the payer.

## 2. What must be proved again

In Lean, for every accepted transition and any predicate:
- fungible conservation and supply (as now, with withdrawals and payments into accounts), and one-to-one conservation of units;
- no unit is minted twice in a domain's history;
- no output is allocated to two inputs;
- a balance falls only by a withdrawal its owner signed or a `SpendCap` of the owner's covers;
- a delegated capability is no wider than its parent;
- over any run of transitions, the total ever used under a capability, its descendants' uses included, is at most its `total`, and what is used in one period at most the period's `amount`;
- no transition id is accepted twice over a run;
- once a capability is revoked, no later transition uses it or anything under it;
- the transition's effects are exactly its guarded consumptions.

For the escrow module: an accepted release pays exactly the seller and an accepted refund exactly the buyer, now with any number of other inputs in the same transition.

## 3. Order

1. Types, codecs and vectors in TypeScript and Lean.
2. The kernel in both, with escrow moved to `@chronolog-ledger/kit`.
3. The CRL context in Rust, TypeScript and Lean; new interpreter pin.
4. Lean proofs.
5. Kit modules: assets, unique assets, vesting, allowances, multi-party approval, swaps, votes.
