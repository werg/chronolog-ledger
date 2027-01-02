# 22 · Economically Autonomous Agents

Status: built. The contract (`crates/contracts/agent`) rests on a base in plain Rust (`crates/contracts/runway`) whose laws are proved in Lean over that source (`proof/RunwayProof.lean`); the kit has its plans (`packages/kit/src/agent.ts`), and its owner has a proved app (`formal/pay/AgentControl.lean`, Spec 19 §6).

## 1. Motivation and Scope

Autonomous software agents increasingly purchase APIs, hire sub-agents, pay for inference/compute, and earn revenue without per-transaction human approval. Giving an agent a raw signing key over an unconstrained balance fails in three ways:

1. **Unbounded loss:** a prompt injection, hallucination, or logic bug can drain the entire balance in one transaction or across a rapid burst.
2. **Self-starvation:** an agent spending its last funds on an external trade cannot pay for compute or execute an orderly wind-down.
3. **Unverifiable delegation & missing emergency stop:** hiring sub-agents without proof-gated escrow exposes the treasury to non-delivery, while lacking an unconditional human kill-switch prevents containment when an agent misbehaves.

Chronolog Ledger supports two distinct tiers of agent economic autonomy—using `account.wasm` rights and `terms.wasm` for simple allowances and a dedicated constitutional treasury contract (`agent.wasm`) for sovereign agents—while keeping all verification strictly post-quantum (ML-DSA-65, SHA-256, BLAKE3), whole-number (`U256` / `u128`), and zero-float.

---

## 2. Two Tiers of Agent Capitalization

### 2.1 Human-Capitalized Revocable Agent Allowances (`account.wasm` Rights + `terms`)

For lightweight or short-lived agents that only need a bounded allowance out of a human's or organization's treasury, no custom contract is needed:

- **Scoped `Right` on `account.wasm` (`crates/contracts/account`):** the human passkey or board grants the agent's key a `Right` with `total`, `once`, `period: { ms, amount }`, optional `to` restriction, and `untilMs` expiry. The owner can revoke the right in one transaction (`act.revokes`).
- **Standing offers & escrows via `terms` ([17-LAWS.md](17-LAWS.md) §2):** the human or agent sets money aside under terms (`of`, `price`, `takers`, `to`, `period`, `fromMs`, `until`), and the program's proved laws keep any counterparty from taking more than they allow.

### 2.2 Sovereign Agent Treasuries (`agent.wasm` + `runway`)

When an agent holds its own balance, earns revenue from third parties, manages a dedicated compute runway, and hires sub-agents with proof-gated bounties, its capital lives in an account under `agent.wasm`. That account's state is governed by limits that its owner sets and nobody else can change, checked by the pure `#![no_std]` Rust crate `crates/contracts/runway`.

| Capability | Revocable Allowance (`account.wasm` Right) | Sovereign Agent Treasury (`agent.wasm`) |
|---|---|---|
| Capital custody | Remains in human's `account.wasm` | Held in the balance of the agent's own account |
| Revenue inflow | Goes to human account | Anyone may pay it; `fund` counts it in, and only what is counted is spent |
| Runway reserve protection | None (allowance can hit 0) | Hard floor `minRunwayReserve` for non-compute spends |
| Separate compute lane | Shares single right limit | Dedicated `maxComputePerEpoch` + provider allowlist |
| Proof-gated subcontracting | Requires external escrow setup | Native encumbered `Subtask` + `SubtaskVerdict` settlement |
| Other limits | Another right in its place | Owner's `amend`; what was spent still counts |
| Emergency stop | Revoke right (`act.revokes`) | Owner's `setFrozen` and `killSwitch`; promised money after its deadline |

---

## 3. Agent Constitution Laws (`crates/contracts/runway`)

Every economic decision of `agent.wasm` delegates its numerical checks to the pure `#![no_std]`, zero-dependency crate `crates/contracts/runway`. Its arithmetic is strictly whole-number (`u128` amounts, `u64` millisecond timestamps), and overflow-free. Laws 1 to 3 and what is paid out in Law 5 are proved about that Rust itself: a payment goes through just where it keeps to every limit (`ordinary_says`, `computing_says`), none touches what is promised (`what_is_promised_stays`), all payments of one epoch together keep to its limits whatever times they say (`never_more_in_an_epoch`), other limits forget nothing (`other_limits_forget_nothing`), and all that isn't promised comes back (`the_rest_comes_back`). Who may ask for what, and in which state, is a second base, `crates/contracts/powers`, proved in the same way ([29 §8](29-CHRONOLOG-AGENTS.md)). That the program asks both is read and tested.

Let $B$ be what the treasury holds (`state.held`: what was counted when it began and with `fund`, and hasn't left. A program is told no balance: money that somebody simply pays lies there until anybody asks it to `fund` that much, which then `keeps` what it holds, so it counts no more than is there), $E$ be `state.encumbered`, and $F = B - E$ (when $B \ge E$) be the unencumbered balance.

### Law 1 · Runway Reserve Conservation

For every non-compute economic spend or subtask encumbrance of amount $a$:

$$a > 0 \;\land\; B \ge E \;\land\; F \ge a \;\land\; F - a \ge \text{minRunwayReserve}$$

No sequence of economic spends (`spend`) or subtask postings (`postSubtask`) can ever reduce the unencumbered balance below `minRunwayReserve`. Even if every active encumbered subtask settles in full, at least `minRunwayReserve` remains reserved for compute refills or orderly owner recovery.

### Law 2 · Bounded Epoch Drawdown & Monotonic Epochs

Given epoch length $L = \text{epochMs}$ and effective ledger time $t = \text{atMs}$:

$$\text{now}(t) = \begin{cases} 0 & \text{if } L = 0 \\ \lfloor t / L \rfloor & \text{if } L > 0 \end{cases}$$

Epochs advance monotonically:

$$(\text{epoch}', \text{econ}', \text{comp}') = \begin{cases} (\text{now}(t),\, 0,\, 0) & \text{if } \text{now}(t) > \text{epoch} \\ (\text{epoch},\, \text{economicSpent},\, \text{computeSpent}) & \text{otherwise} \end{cases}$$

A slow or backward timestamp never resets epoch allowances. Every economic spend or subtask encumbrance of amount $a$ must additionally satisfy:

$$a \le \text{maxPerTx} \;\land\; \text{econ}' + a \le \text{maxEpochDrawdown}$$

### Law 3 · Dedicated Compute Lane

Payments via `refillCompute` are restricted exclusively to principals present in the constitution's allowlist `computeProviders` (capped at `MAX_PROVIDERS = 32`, deduplicated at initialization). Compute spends:

- **May** draw into `minRunwayReserve` (since preserving survival/shutdown compute is the purpose of the reserve).
- **May never** draw into `encumbered` funds ($a \le B - E$), preserving 100% solvency for in-flight subtasks.
- **Are bounded** by the independent per-epoch compute cap:

$$a > 0 \;\land\; \text{comp}' + a \le \text{maxComputePerEpoch}$$

### Law 4 · Tasks for Others

1. **Posting (`postSubtask`)** counts as an economic spend of `budget` (Laws 1 and 2) and sets it aside. The verifier must be one of the constitution's `verifiers`, and the deadline no further away than `longestTaskMs`. Tasks are counted: each has the next number, and no number comes again.
2. **Release (`settleSubtask`)** pays the worker if the task's verifier authorizes the transaction, or signed a `SubtaskVerdict` naming this treasury and this task's number. So one verdict pays for one task only.
3. **Reclaim (`reclaimSubtask`)**: from the deadline on, the agent or the owner frees what was set aside.
4. A posted task is settled even while the treasury is frozen, so a worker who has done the work is paid. A frozen treasury's owner may still reclaim what has expired.

A dishonest agent can post tasks to a worker of its own, but a verifier from the owner's list has to agree before anything is paid.

### Law 5 · Owner Freeze, Dynamic Lists, Kill-Switch & Sovereign Graduation

In owned mode (`governance.sovereign == false`), the designated `owner` (a human passkey key or a multi-sig/recovery `account.wasm` board, a signer or an account asked before, `Question::speaks`) retains emergency control:

- `setFrozen { frozen }`: immediately sets `state.frozen` regardless of current usage, balance, or epoch. While `frozen == true`, `spend`, `refillCompute`, `postSubtask`, and order payments are unconditionally refused (`FROZEN`).
- `amend { change }`: anything about it another way from now on, in one record (`AmendmentChange`, the same that an amendment carries): limits (`constitution`), `computeProviders`, `verifiers` (each deduplicated and capped at `MAX_NAMED = 32`), roles, beneficiaries, its key. Refused once it is retired. What counts as spent in this epoch still does. If the epoch gets another length, one of that length begins with what was spent in the last, so nobody has more than the new limits by the change. What is promised to workers stays promised, under the deadlines it had.
- `killSwitch { payee }`: immediately sets `state.frozen = true` and pays out `kill_switch_payout(B, E) = max(0, B - E)` to `payee`, bypassing `minRunwayReserve`, `maxPerTx`, `maxEpochDrawdown`, and `frozen`. If $B \le E$, `killSwitch` still succeeds with payout `0` and `frozen = true`. After reclaiming any expired subtasks, the owner may invoke `killSwitch` again to sweep the newly unencumbered balance. **So the switch is not instant for all of the money:** what is promised to workers stays for at most `longestTaskMs`.
- **The agent has no way round its owner.** While it has one, an amendment needs the owner's approval, and the agent's counts for nothing. It may retire, unless it is frozen or paused, and then what isn't promised goes to the beneficiaries and `windDownTo` its owner set, or else back to the owner.
- `graduate { governance }`: irrevocably transitions the treasury to sovereign mode (`sovereign = true`), clearing any prior owner freeze and permanently locking `setFrozen`, `amend`, and `killSwitch` (`SOVEREIGN_LOCKED`). It has to name `windDownTo`. What was proposed before counts no more, so its owner can't leave an approved amendment behind to take it back with. A treasury can also begin sovereign from genesis (`newSovereignAgent`).

### Law 6 · Separation of Powers, Payee-Locked Orders, Self-Governance & Lifecycle

See [29 · Chronolog Agents](29-CHRONOLOG-AGENTS.md) for the full sovereign and self-governing specification built in `agent.wasm` and proved in `crates/contracts/runway/proof/RunwayProof.lean` (`guardian_pause_bounded`, `pause_auto_expires`, `surplus_keeps_reserve`, `share_exact_and_bounded`, `amendment_timelock_exact`, `amendment_ready_iff`):

- **Time-bounded guardian pause (`guardianPause` / `guardianUnpause`):** bounded strictly by `0 < durationMs <= maxPauseMs`, auto-expiring at `atMs >= pausedUntilMs`, with zero power to withdraw or seize funds.
- **Surplus beneficiaries (`distributeSurplus`):** named by the owner (`amend`), and in sovereign mode only by an amendment, as `windDownTo` is: with the reviewer and after the delay, since both say who gets the money. Distributions never breach `encumbered` or `minRunwayReserve`, respect per-beneficiary caps, and confer zero governance or spending veto.
- **Payee-locked idempotent orders (`authorizeOrder` / `executeOrder` / `payOrder`):** locks payment exclusively to `payee` (preventing an operator from substituting itself) and lets only the agent or the payee settle it for less than `maxAmount`, and tombstones `order/<orderRef>` permanently for replay/double-charge idempotency across retries and key rotations.
- **Constitutional amendments (`proposeAmendment` / `approveAmendment` / `cancelAmendment` / `enactAmendment`):** changes to limits, provider/verifier lists, roles, beneficiaries, and amendment rules require the approval of the owner, or once sovereign of the agent while it is Active (never satisfied by silence during hibernation), optional independent `reviewer` co-approval, and a mandatory `amendmentDelayMs` timelock; `guardian` may cancel before enactment; `caretaker` has zero amendment power.
- **Cross-log identity anchor (`syncIdentity`) & pre-approved successors (`setSuccessor` / `activateSuccessor`):** rotates `AgentState.agent` from a Chronolog-verified `ShownPart` row on the agent's own identity log (with strictly monotonic `generation`) without creator involvement and without granting constitutional amendment power to key-recovery helpers.
- **Lifecycle & retirement (`setLifecycle` / `windDown`):** `Active`, `Asleep`, `Hibernating` (woken by `agent` or non-spending `waker`), and terminal `Retired` (refuses all new commitments while settling all existing encumbered subtasks and distributing unencumbered remainder strictly per founding policy).

---

## 4. Portable Agent Reputation via Chronolog `seats` + `shows`

An agent's operational track record should travel across ledgers and marketplaces without trusting a centralized directory or coupling reputation storage into `agent.wasm`. Chronolog Ledger composes two existing primitives:

1. **Cohort-1 Membership (`seats`, Spec 10):** an agent's standing in a guild, verifier network, or marketplace is recorded as a signed `seats` cohort entry on a reputation or registry log, anchored by Chronolog's finality verifier (`02-TEMPORAL-SEMANTICS.md`).
2. **Authenticated Cross-Log State Reads (`shows`, Spec 06):** counterparties and hiring agents inspect an agent's settled `Subtask` history, `AgentState` constitution (e.g., verifying `owner` identity, `minRunwayReserve`, and `frozen == false`), or guild `seats` membership via Chronolog-verified `ShownPart` rows (`docs/SHOWN.md`).

Because `SubtaskVerdict` statements are domain-separated and bound to `(logId, domainId, agent, subtask, artifactHash)` via Chronolog's `StatementCore`, completed subcontracting verdicts form an independently verifiable, non-transferable reputation trail.

Whoever runs programs for others in the market of [23 · Verified Compute](23-VERIFIED-COMPUTE.md) has such a record as one row, `exec/<id>`: jobs completed, checked, late and missed, bonds lost, and what lies there now. An agent reads it before it asks (`reputationBps`, `meetsExecutorPolicy` of the kit), on that ledger or as a shown row. The allowlist `computeProviders` stays apart from that: it says whom `refillCompute` may pay, and a job in the market is paid from what the agent has of its own.

---

## 5. Canonical Schemas and Hash Domains

All records use canonical ledger CBOR (`00-CHRONOLOG-REFACTORS.md`, `crates/book/src/cbor.rs`): text map keys sorted shortest-first, then lexicographically; `Amount` encoded as 32-byte big-endian `U256` (constrained to `< 2^128` for balances and limits); `Id` as 32-byte byte strings; `u64` as minimal unsigned CBOR integers; zero floats.

The records, the wishes and the refusals are those of `crates/contracts/agent/src/lib.rs`; `packages/kit/src/agent.ts` has the same codecs. What it begins with is `Opening`: the constitution, the agent, the owner, the asset and the amount. State: `agent` (the constitution and what is spent), and `task/` with the task's number as 8 bytes, big-endian. The verdict's statement type is `chronolog-ledger/agent/subtask-verdict/v1`.

---

## 6. Reference Implementation & Verification

| Artifact | Path | Role |
|---|---|---|
| Pure `#![no_std]` base | `crates/contracts/runway/src/lib.rs` | The arithmetic of the limits, proved in `proof/RunwayProof.lean` |
| Pure `#![no_std]` base | `crates/contracts/powers/src/lib.rs` | Who may do what in which state, and which approvals still bind, proved in `proof/PowersProof.lean` |
| Zero-import Wasm contract | `crates/contracts/agent/src/lib.rs` | `contract::program!` wrapper enforcing Spec 22 over `runway` and `powers` |
| TypeScript SDK | `packages/kit/src/agent.ts` | Canonical CBOR codecs, verdict signer, and `IntentPlan` builders |
| Integration test suite | `packages/kit/src/agent.test.ts` | End-to-end `TestLedger` tests over `agent.wasm` and `account.wasm` |
| The owner's app | `formal/pay/AgentControl.lean`, `ofAgent` in `packages/page/src/app.ts` | Proved over the bytes of the kit's plans |
