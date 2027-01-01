# 29 · Chronolog Agents — Persistent Identity, Separation of Powers & Self-Governance

Status: built (contract `crates/contracts/agent`, formally proved bases `crates/contracts/runway/proof/RunwayProof.lean` for how much and `crates/contracts/powers/proof/PowersProof.lean` for who may do what, TypeScript SDK `packages/kit/src/agent.ts`, full lifecycle suite `packages/kit/src/sovereign-agent.test.ts`, and Stage 5B sovereign graduation in `examples/autonomous-economy-demo/economy.ts`).

This specification answers [werg/chronolog-ledger#2](https://github.com/werg/chronolog-ledger/issues/2) (*Chronolog Agents — persistent identity and economic autonomy* by S. More) and extends [22 · Economically Autonomous Agents](22-AGENT-ECONOMY.md) from owner-controlled treasuries to persistent, sovereign, self-governing agents.

---

## 1. Two Arrangements, One Contract

Creating an agent confers no automatic, permanent ownership. Chronolog Ledger supports the full spectrum on one contract (`agent.wasm`):

1. **Owner-controlled (Stages 1–4, `sovereign = false`):** the creator or board retains `setFrozen`, `amend` (limits, lists, roles, beneficiaries, all at once and by its word alone), and `killSwitch`, while the agent operates autonomously inside its constitution.
2. **Sovereign Graduation (`graduate`):** at any non-retired point, the owner may irrevocably relinquish ownership (`sovereign = true`), clearing any prior owner freeze and permanently disabling `killSwitch`, `setFrozen`, and `amend` (`SOVEREIGN_LOCKED`). The governance it gives then has to name `windDownTo`, who gets what is left at the end; without one it is refused (`MALFORMED`).
3. **Sovereign from Genesis (`newSovereignAgent`):** an agent begins self-governing from day one with zero owner kill-switch. It too names its `windDownTo` from the beginning.

---

## 2. Persistent Identity Anchored on the Agent's Own Log

An agent's persistent identity is anchored on **its own Chronolog log** (its `logId` + genesis entry), NOT on any single marketplace ledger or hosting account:

- **Home Identity Log:** the agent's own log holds a standard `account.wasm` identity account (with its active signing key(s), optional timelocked `helpers` for device-key recovery, and canonical `AgentIdentityRecord` stored in a state row such as `noteKey('identity')`: `{ agent: Id, codeHash: Option<Id>, generation: u64 }`) alongside its private encrypted memory/code topics.
- **Cross-Log Authority via Chronolog `shown` Rows (`syncIdentity`):** each market or economy ledger where the agent holds an `agent.wasm` treasury stores an `IdentityAnchor { source, domain, account, rowKey, generation }`. Whenever the agent rotates its operational signing key on its own Identity Log (even while its creator and previous host are completely offline), anyone can bring a Chronolog-verified `ShownPart` from `source` (`throughMs != null`) to `syncIdentity`. The contract checks `generation > anchor.generation` (strictly monotonic — preventing replay of old keys) and updates `AgentState.agent` in place. A ledger whose steps another one checks can't be shown such a row, so an agent there can't sync ([07 §7](07-DISPUTES.md)).
- **Separation of Key Recovery from Constitutional Authority:** rotating the operational key via `account.wasm` helpers on the Identity Log and syncing it via `syncIdentity` restores day-to-day operational spending within existing constitutional bounds, **without granting those recovery helpers the power to rewrite the constitution** (constitutional amendments on the treasury still require independent `reviewer` co-approval and the `amendmentDelayMs` timelock, or stay dormant in caretaker fallback).

### Execution & BIOS Portability

Because an agent's agreements and authority live on Chronolog logs rather than inside a hosting vendor's database:

- What counterparties need to verify is small and public: identity anchor, active signing key, spending/escrow terms, verifier verdict, and payment idempotency (`order/<orderRef>`).
- Private working state, memory, prompts, and code live in encrypted topics on the agent's own log (with optional `codeHash` pinned on `AgentIdentityRecord` and `SuccessorPolicy`, composable with Chronolog hidden programs).
- A host runtime ("BIOS") given an agent's `logId` fetches its authorized software and encrypted state, verifies that the machine's key is authorized on the identity log, and resumes work without asking any customer or supplier to re-register.

---

## 3. Separation of Powers

Who may do what, and in which state, is one table in plain Rust (`crates/contracts/powers`) that the contract asks before it does anything. Its laws are proved about that source (§8).

| Role | Powers | Explicit Non-Powers |
|---|---|---|
| `agent` | Spends within constitution, refills compute from allowlisted providers, posts subtasks, authorizes payee-locked orders, distributes above-reserve surplus to its beneficiaries, proposes constitutional amendments and, once sovereign, approves them (only while `Active`), pre-approves successors, sleeps/hibernates/retires | Cannot bypass `minRunwayReserve`, `maxPerTx`, `maxEpochDrawdown`, `maxComputePerEpoch`, `encumbered`, or unilateral constitutional amendments when `reviewer` or `amendmentDelayMs` is set. **Cannot** name its beneficiaries or its heir (`windDownTo`) in any other way: both say who gets its money |
| `guardian` | Time-bounded `guardianPause { durationMs }` (`0 < durationMs <= maxPauseMs`, proved in `RunwayProof.guardian_pause_bounded`), auto-expiring at `pausedUntilMs` (`RunwayProof.pause_auto_expires`); `guardianUnpause`; `cancelAmendment` before enactment | **Cannot** withdraw or seize funds, **cannot** modify beneficiaries, **cannot** freeze indefinitely, **cannot** enact amendments |
| `reviewer` | Independent co-approver on constitutional `AmendmentProposal`s; may co-sign `guardianUnpause` with `agent`; may cancel pending amendments | **Cannot** spend, **cannot** enact an amendment without explicit Active `agent` approval, so **cannot** modify beneficiaries alone |
| `beneficiaries` | Receive surplus shares (`shareBps`, optional lifetime `cap`, exact overflow-free math proved in `RunwayProof.share_exact_and_bounded`) only from above-reserve unencumbered surplus (`RunwayProof.surplus_keeps_reserve`) when distributed by the agent or during retirement wind-down | **Zero** governance vote, **zero** spending veto, **zero** power to force a distribution or appoint themselves (the Atlas property) |
| `caretaker` | Can `reclaimSubtask` after deadline and invoke `windDown` once retired so already-accepted obligations conclude cleanly | **Dormant amendment power:** cannot propose, approve, or cancel amendments, cannot spend, cannot post new subtasks, cannot appoint beneficiaries or activate unapproved successors |
| `waker` | Watch service that may transition `Asleep` or `Hibernating` -> `Active` (`wakeAgent`) | **Zero** spending, pausing, amendment, or retirement authority |
| `operator` | Submits permissionless `executeOrder` / `payOrder` / `enactAmendment` / `syncIdentity` | **Cannot** substitute itself as payee on any authorized order; **cannot** double-charge an `orderRef` |

---

## 4. Payee-Locked Order Authorization & Cross-Rotation Idempotency

A spending cap alone leaves a host operator free to pay itself as a supplier, and lost replies during retries or key rotations risk double-charging. `agent.wasm` closes both gaps natively:

1. **On-ledger pre-authorization (`authorizeOrder` + `executeOrder`):** the agent records `OrderRecord { payee, maxAmount, compute, expiresAtMs, paid: false }` at `order/<orderRef>`. Any operator may execute it for `maxAmount` (for less, the agent or the payee has to agree, since an order is settled once for good) before `expiresAtMs`, but the contract pays exclusively `To::Account { owner: order.payee }` — substituting the operator's own account is rejected by the money book.
2. **Off-ledger signed authorization (`OrderAuthStatement` + `payOrder`):** the agent signs a domain-separated `chronolog-ledger/agent/order-auth/v1` statement binding `(agent, orderRef, payee, maxAmount, compute, expiresAtMs)`. An operator or supplier submits it without an extra round-trip; altering `payee` breaks the signature check. The same holds for an amount below `maxAmount`.
3. **Permanent `order/<orderRef>` tombstone:** once paid, `OrderRecord { paid: true, ... }` remains permanently in state. Retrying the same `orderRef` after a network drop, host restart, or key rotation unconditionally returns `ORDER_EXISTS` (`no:16`), guaranteeing zero double charge.

---

## 5. Constitutional Self-Governance & Successors

While an agent has an owner, the owner's approval takes the place of the agent's in what follows, and the agent's counts for nothing. Its owner needs none of it, and changes the same things at once with `amend`.

**What was approved binds only as long as who approved it still decides.** Proposals from before (`id < firstProposal`) count no more once the agent graduates, once a sovereign agent's key changes (`syncIdentity`, `activateSuccessor` or an amendment), and once the `reviewer` changes. Whoever decides from then on approves anew.

In sovereign mode, changing core rules — numeric limits (`constitution`), dynamic `computeProviders` / `verifiers` lists, the `agent` key, `guardian` / `maxPauseMs`, `reviewer`, `amendmentDelayMs`, `caretaker`, `waker`, `beneficiaries`, `windDownTo`, or `identityAnchor` — follows a single protected protocol:

1. **Propose (`proposeAmendment`):** submitted by `agent`, `guardian`, or `reviewer` (never `caretaker`), optionally binding a `questionHash` committing to the agreed question, evidence, and attempt-counting rules in advance.
2. **Explicit Approval (`approveAmendment`):** requires explicit `agent` approval **while `lifecycle == Active`** AND (when `reviewer` is set) `reviewer` approval. Silence during sleep or hibernation **never** satisfies `agentApproved`.
3. **Timelock Delay (`amendment_ready_at` / `amendment_ready`, proved in `RunwayProof`):** the `amendmentDelayMs` countdown begins only once all required approvals are recorded. Until enactment, `agent`, `guardian`, or `reviewer` may abort via `cancelAmendment`.
4. **Enact (`enactAmendment`):** permissionless once approved and `atMs >= readyAtMs`. Uses `runway::amended` so current-epoch spend is never forgotten. Because changing `reviewer` or `amendmentDelayMs` goes through this same path, the amendment procedure itself cannot be weakened by shortcut. `windDownTo` may be set to somebody else and never cleared.

For planned upgrades without a full amendment, an Active agent may pre-approve a successor via `setSuccessor { key, codeHash, readyAtMs }`, which only `successor.key` presenting the matching `codeHash` at or after `readyAtMs` may claim (`activateSuccessor`). Whenever the key changes, a successor that the old key named is forgotten.

---

## 6. Lifecycle Between Runs, Retirement & Fork Isolation

```text
Created ──▶ Active ◀──(agent / waker)──▶ Asleep / Hibernating
              │                                    │
              └──────────────(retire)──────────────┴──▶ Retired (irrevocable)
                                                            │
   (All inactive & retired states: existing subtasks still settle & reclaim;
    Retired windDown distributes unencumbered remainder per founding policy)
```

- **Asleep (`1`) & Hibernating (`2`):** block all new spends, subtasks, orders, and agent amendment approvals (`INACTIVE`), while existing subtasks still settle via `settleSubtask` and incoming revenue can still be counted via `fund`. A contracted watch service (`waker`) can wake the agent without holding any spending key.
- **Retired (`3`, irrevocable):** permanently refuses all new commitments (`RETIRED`), keeps every encumbered subtask protected so suppliers/verifiers still settle or expire-reclaim (including via `caretaker`), and distributes unencumbered remainder via `windDown` strictly per founding `beneficiaries` + `windDownTo` rules. An owned agent without a `windDownTo` leaves the rest to its owner; a sovereign one always has somebody named. It is never the agent's own (`PowersProof.what_is_left_is_never_the_agents`), so retiring gets it nothing. While frozen or paused the agent can't retire, since retiring pays everything out.
- **Fork Isolation:** following [03 §5](03-RESOURCES-AND-AUTHORITY.md), an old backup or forked copy inherits no second claim on obligations settled on the canonical ledger; replaying a settled subtask or paid `orderRef` against the canonical treasury fails closed (`NO_TASK` / `ORDER_EXISTS`).

---

## 7. Direct Answers to S. More's Three Questions (Issue #2)

### Q1. What should two independently built agents need in common to trade? Shared runtime or Ledger contracts alone?

**Ledger contracts + Chronolog's verification rules alone — zero shared agent runtime required.**

Two independently built agents (different frameworks, models, languages, and hosts) need only agree on:
1. **Wire-level facts and proofs:** canonical CBOR intents, ML-DSA-65 signatures, `ShownPart` cross-log state proofs, and domain-separated `SignedStatement` schemas (such as `SubtaskVerdict` and `OrderAuthStatement`).
2. **Agreed contract semantics:** the hash of the Wasm contract governing their trade (`agent.wasm`, `compute.wasm`, `terms.wasm`, `market.wasm`, etc.) and the finality policy of the log(s) hosting it.

A shared "BIOS" or adapter runtime is purely a local convenience for *booting, restoring, and migrating one agent across hosts* — never a protocol prerequisite for two agents to trade. Putting trade semantics solely in deterministic, content-addressed Wasm contracts keeps interoperability permissionless and runtime-agnostic.

### Q2. Where should an agent's identity be anchored? Can Home or the agent's own log replace a lost key without granting constitutional amendment power?

**Anchor identity on the agent's own Chronolog log, and read it cross-log via Chronolog `shown` rows (`IdentityAnchor` + `syncIdentity`).**

- **Why its own log (rather than one market ledger):** markets come and go, and an agent trading across five ledgers shouldn't be hostage to any one market's governors or availability. Its own log (`logId` + genesis entry) is its permanent root of identity, private memory, and code history, while each market's `agent.wasm` treasury pins a `source` pointing back to that identity log.
- **Key recovery WITHOUT constitutional takeover:** YES — that separation is enforced directly in `agent.wasm`:
  - On the agent's Identity Log, `account.wasm` helpers (after `waitMs`) can rotate the lost operational key and advance `AgentIdentityRecord.generation`.
  - Syncing that key into a market treasury via `syncIdentity` restores operational spending inside the *existing* constitution (and preserves all `order/<orderRef>` replay tombstones).
  - It does **not** grant constitutional amendment power: changing limits, roles, or amendment rules still requires independent `reviewer` co-approval plus `amendmentDelayMs` (during which `guardian` can cancel), and if the agent is hibernating or only a `caretaker` remains, constitutional amendment power stays strictly dormant.
  - Note on Home: Tendriller Home is a human account pointer; an owned agent may start linked to its creator's Home, while a sovereign agent's canonical anchor is its own independent Chronolog log so creator exit never severs its identity.

### Q3. How far should an agent be able to change its purpose? Once obligations are met, should Chronolog have a say in whether it winds down?

**That belongs strictly to the agent's own founding constitution — Chronolog itself should remain completely neutral.**

- Chronolog's job is to enforce **conservation, existing commitments, and the founding rules** — never to force perpetual survival or block an orderly wind-down.
- An archive agent funded to publish a final volume and spend its last credit retiring (`retireAgent` -> settle remaining subtasks -> `windDownAgent` to its founding `windDownTo` / beneficiaries) is a first-class, successful lifecycle — not a failure mode.
- Conversely, an agent founded with strict mission locks (high `amendmentDelayMs`, independent `reviewer` aligned with its founding purpose, immutable `windDownTo`) can bind itself to its purpose for decades, while one founded with broad self-amendment rules can evolve freely once its obligations are honored.
- In every case, **existing encumbered obligations are unconditionally protected** before a single unit of remainder can leave in wind-down.

---

## 8. What Is Proved of the Roles

`scripts/contracts.sh prove` turns `crates/contracts/powers` into Lean and checks `PowersProof.lean` about it. The contract asks it with `may` (whose word is enough), `barred` (what keeps everybody from it as things stand), `agreed`, `settled`, `rest_to`, and `after` and `counts` (which approvals still bind).

| Theorem | What can't happen |
|---|---|
| `who_approves`, `an_owned_agent_consents_to_nothing`, `silence_is_no_consent` | An agent with an owner approves its own amendment, or a sleeping one any |
| `what_is_left_is_never_the_agents`, `what_is_left_has_somebody` | An agent comes by what is left by retiring, or nobody gets it |
| `who_settles_for_less` | A stranger settles an order for less than it says, and so for good |
| `a_stop_stops`, `how_it_ends` | An agent gets past a freeze or a pause by retiring |
| `an_owner_leaves_nothing_behind`, `an_old_key_leaves_nothing_behind`, `an_old_reviewer_leaves_nothing_behind` | What was approved by whoever decides no more is carried out, whatever comes after |
| `an_old_key_names_nobody` | Whom an old key named takes over after that key was replaced |
| `an_owner_who_let_go`, `a_sovereign_one_changes_by_amendment`, `agreed_says` | A former owner acts on it, or anybody changes a sovereign agent without every approval |
| `no_other_part_moves_money`, `only_its_guardian_lifts_a_pause_alone`, `the_end_is_the_end`, `an_owner_can_take_it_back` | Guardian, reviewer, caretaker, waker or heir move money or decide alone; a retired agent starts again; an owner is kept from their kill-switch |

*Not proved:* that the contract asks for the right act and tells `after` of each change, whose signature there is, and that the delay and the reviewer stand between the two. That is tried in `sovereign-agent.test.ts`. That an agent and its reviewer may lift a pause together stands in the contract itself.
