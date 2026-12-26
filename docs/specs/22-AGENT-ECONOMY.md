# 22 · Economically Autonomous Agents

Status: specification + pure-Rust `#![no_std]` base (`crates/contracts/runway`), zero-import Wasm contract (`crates/contracts/agent`), and TypeScript SDK (`packages/kit/src/agent.ts`).

## 1. Motivation and Scope

Autonomous software agents increasingly purchase APIs, hire sub-agents, pay for inference/compute, and earn revenue without per-transaction human approval. Giving an agent a raw signing key over an unconstrained balance fails in three ways:

1. **Unbounded loss:** a prompt injection, hallucination, or logic bug can drain the entire balance in one transaction or across a rapid burst.
2. **Self-starvation:** an agent spending its last funds on an external trade cannot pay for compute or execute an orderly wind-down.
3. **Unverifiable delegation & missing emergency stop:** hiring sub-agents without proof-gated escrow exposes the treasury to non-delivery, while lacking an unconditional human kill-switch prevents containment when an agent misbehaves.

Chronolog Ledger supports two distinct tiers of agent economic autonomy—using existing ledger primitives for simple purses and a dedicated constitutional treasury contract (`agent.wasm`) for sovereign agents—while keeping all verification strictly post-quantum (ML-DSA-65, SHA-256, BLAKE3), whole-number (`U256` / `u128`), and zero-float.

---

## 2. Two Tiers of Agent Capitalization

### 2.1 Human-Capitalized Revocable Agent Purses (Rows + Standing Rights)

For lightweight or short-lived agents that only need a bounded allowance out of a human's or organization's treasury, no custom contract is needed:

- **Scoped `Right` on `account.wasm` (`crates/contracts/account`):** the human passkey or board grants the agent's key a `Right` with `total`, `once`, `period: { ms, amount }`, optional `to` restriction, and `untilMs` expiry. The owner can revoke the right in one transaction (`act.revokes`).
- **Standing offers & escrows via Rows (`03-RESOURCES-AND-AUTHORITY.md`):** the human or agent lays rows with explicit `RowTerms` (`of`, `least`, `per`, `from`, `until`, `only`), relying on kernel-enforced conservation so no counterparty can take more than the row's terms allow.

### 2.2 Sovereign Agent Treasuries (`agent.wasm` + `runway`)

When an agent holds its own balance, earns revenue from third parties, manages a dedicated compute runway, and hires sub-agents with proof-gated bounties, its capital lives in an `agent.wasm` thing. The thing's state is governed by an immutable constitutional policy checked by the pure `#![no_std]` Rust crate `crates/contracts/runway`.

| Capability | Revocable Purse (`account.wasm` Right) | Sovereign Agent Treasury (`agent.wasm`) |
|---|---|---|
| Capital custody | Remains in human's `account.wasm` | Held in agent thing's own balance row |
| Revenue inflow | Goes to human account | Anyone may deposit via `fund` or direct payment |
| Runway reserve protection | None (allowance can hit 0) | Hard floor `minRunwayReserve` for non-compute spends |
| Separate compute lane | Shares single right limit | Dedicated `maxComputePerEpoch` + provider allowlist |
| Proof-gated subcontracting | Requires external escrow setup | Native encumbered `Subtask` + `SubtaskVerdict` settlement |
| Emergency stop | Revoke right (`act.revokes`) | Unconditional owner `setFrozen` and `killSwitch` |

---

## 3. Agent Constitution Laws (`crates/contracts/runway`)

Every economic decision of `agent.wasm` delegates its numerical checks to the pure `#![no_std]`, zero-dependency crate `crates/contracts/runway`. Its arithmetic is strictly whole-number (`u128` amounts, `u64` millisecond timestamps), overflow-free, and structured for Aeneas translation to Lean.

Let $B$ be the treasury's current free balance row for `asset` (`q.rows[q.mine(&asset)].amount`), $E$ be `state.encumbered`, and $F = B - E$ (when $B \ge E$) be the unencumbered balance.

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

### Law 4 · Proof-Gated Subcontracting

An agent delegates work via `postSubtask`:

1. Posting a subtask with unique 32-byte `subtask` ID and `deadlineMs > atMs` runs Law 1 & Law 2 (`check_economic_spend`) for `budget`, increases `encumbered` by `budget`, and writes a `Subtask` record at state key `b"task/" || subtask`.
2. **Release (`settleSubtask`):** transfers `budget` to `worker`, decrements `encumbered` by `budget`, and drops `b"task/" || subtask` **if and only if** the subtask's designated `verifier` either:
   - authorizes the transaction directly (`contract::account::says(q, &task.verifier)` — supporting both bare keys and multi-sig `account.wasm` verifier committees), or
   - signed a `SignedStatement` of type `chronolog-ledger/agent/subtask-verdict/v1` whose canonical CBOR payload (`SubtaskVerdict`) binds `(agent == q.me, subtask == id, artifactHash == artifact_hash)`.
3. **Timeout Reclaim (`reclaimSubtask`):** at or after `deadlineMs` (`q.at_ms >= task.deadline_ms`), either `agent` or `owner` may drop the subtask row and decrement `encumbered` by `budget`, returning the funds to the treasury's unencumbered pool.
4. **Solvency under freeze/kill-switch:** settling an already-posted subtask remains permitted even while `frozen == true` so honest workers cannot be rugged mid-execution; conversely, reclaiming an expired subtask remains permitted to `owner` even while `frozen == true`.

### Law 5 · Unconditional Owner Freeze & Kill-Switch

The designated `owner` (a human passkey key or a multi-sig/recovery `account.wasm` board, checked via `contract::account::says(q, &state.owner)`) holds unconditional override authority:

- `setFrozen { frozen }`: immediately sets `state.frozen` regardless of current usage, balance, or epoch. While `frozen == true`, `spend`, `refillCompute`, and `postSubtask` are unconditionally refused (`FROZEN`).
- `killSwitch { payee }`: immediately sets `state.frozen = true` and pays out `kill_switch_payout(B, E) = max(0, B - E)` to `payee`, bypassing `minRunwayReserve`, `maxPerTx`, `maxEpochDrawdown`, and `frozen`. If $B \le E$, `killSwitch` still succeeds with payout `0` and `frozen = true`. After reclaiming any expired subtasks, the owner may invoke `killSwitch` again to sweep the newly unencumbered balance.

---

## 4. Portable Agent Reputation via Chronolog `seats` + `shows`

An agent's operational track record should travel across ledgers and marketplaces without trusting a centralized directory or coupling reputation storage into `agent.wasm`. Chronolog Ledger composes two existing primitives:

1. **Cohort-1 Membership (`seats`, Spec 10):** an agent's standing in a guild, verifier network, or marketplace is recorded as a signed `seats` cohort entry on a reputation or registry log, anchored by Chronolog's finality verifier (`02-TEMPORAL-SEMANTICS.md`).
2. **Authenticated Cross-Log State Reads (`shows`, Spec 06):** counterparties and hiring agents inspect an agent's settled `Subtask` history, `AgentState` constitution (e.g., verifying `owner` identity, `minRunwayReserve`, and `frozen == false`), or guild `seats` membership via Chronolog-verified `ShownPart` rows (`docs/SHOWN.md`).

Because `SubtaskVerdict` statements are domain-separated and bound to `(logId, domainId, agent, subtask, artifactHash)` via Chronolog's `StatementCore`, completed subcontracting verdicts form an independently verifiable, non-transferable reputation trail.

---

## 5. Canonical Schemas and Hash Domains

All records use canonical ledger CBOR (`00-CHRONOLOG-REFACTORS.md`, `crates/ledger/src/cbor.rs`): text map keys sorted shortest-first, then lexicographically; `Amount` encoded as 32-byte big-endian `U256` (constrained to `< 2^128` for balances and limits); `Id` as 32-byte byte strings; `u64` as minimal unsigned CBOR integers; zero floats.

### 5.1 State Keys

| Key | Value Schema | Description |
|---|---|---|
| `b"agent"` | `AgentState` | Singleton treasury state and constitution |
| `b"task/" \|\| subtaskId` (37 bytes) | `Subtask` | Active proof-gated subtask encumbrance |

### 5.2 Hash Preimage / Statement Type Tag

| Purpose | Preimage / Tag | Derivation |
|---|---|---|
| Subtask verdict statement type | `"chronolog-ledger/agent/subtask-verdict/v1"` | `statement_type("chronolog-ledger/agent/subtask-verdict/v1")` (`SHA-256("chronolog-ledger/statement-type/v1" \|\| u32be(len) \|\| name)`) |

### 5.3 Record & Choice Definitions

```text
AgentConstitution = {
  "epochMs":            u64,
  "maxPerTx":           Amount,
  "maxEpochDrawdown":   Amount,
  "minRunwayReserve":   Amount,
  "maxComputePerEpoch": Amount
}

AgentState = {
  "agent":            Id,
  "asset":            Id,
  "epoch":            u64,
  "owner":            Id,
  "frozen":           bool,
  "encumbered":       Amount,
  "computeSpent":     Amount,
  "constitution":     AgentConstitution,
  "economicSpent":    Amount,
  "computeProviders": [Id]        // <= 32 unique principals
}

Subtask = {
  "budget":     Amount,
  "worker":     Id,
  "verifier":   Id,
  "deadlineMs": u64
}

SubtaskVerdict = {
  "agent":        Id,             // treasury thing ID (q.me)
  "subtask":      Id,             // 32-byte subtask ID
  "artifactHash": Id              // 32-byte digest of verified output artifact
}

AgentWish =
  | { "kind": "begin",
      "agent": Id, "asset": Id, "owner": Id, "epochMs": u64, "maxPerTx": Amount,
      "computeProviders": [Id], "maxEpochDrawdown": Amount,
      "minRunwayReserve": Amount, "maxComputePerEpoch": Amount }
  | { "kind": "fund",           "amount": Amount }
  | { "kind": "spend",          "payee": Id, "amount": Amount }
  | { "kind": "refillCompute",  "amount": Amount, "provider": Id }
  | { "kind": "postSubtask",    "budget": Amount, "worker": Id, "subtask": Id, "verifier": Id, "deadlineMs": u64 }
  | { "kind": "settleSubtask",  "subtask": Id, "artifactHash": Id }
  | { "kind": "reclaimSubtask", "subtask": Id }
  | { "kind": "setFrozen",      "frozen": bool }
  | { "kind": "killSwitch",     "payee": Id }
```

### 5.4 Refusal Codes

| Code | Name | Meaning |
|---|---|---|
| `ask:no(1)` | `NOT_NAMED` | Required state key or balance row omitted from ask |
| `ask:no(2)` | `MALFORMED` | Invalid CBOR, zero/overflow amount, invalid deadline, duplicate/excess providers, or uninitialized treasury |
| `ask:no(3)` | `NOT_ALLOWED` | Caller lacks required authority (`owner`, `agent`, `verifier`, or valid `SubtaskVerdict`) |
| `ask:no(4)` | `FROZEN` | Treasury is frozen; spending, compute refills, and subtask posting are halted |
| `ask:no(5)` | `OVER_LIMIT` | Runway reserve conservation, `maxPerTx`, `maxEpochDrawdown`, or `maxComputePerEpoch` violated |
| `ask:no(6)` | `UNKNOWN_PROVIDER` | Compute provider is not in `computeProviders` |
| `ask:no(7)` | `TASK_EXISTS` | Active subtask with the same `subtask` ID already exists |
| `ask:no(8)` | `NO_TASK` | Referenced `subtask` ID does not exist (never posted or already settled/reclaimed) |
| `ask:no(9)` | `NOT_EXPIRED` | `reclaimSubtask` attempted while `atMs < deadlineMs` |
| `ask:no(10)` | `THERE_ALREADY` | `begin` attempted on an already-initialized treasury |

---

## 6. Reference Implementation & Verification

| Artifact | Path | Role |
|---|---|---|
| Pure `#![no_std]` base | `crates/contracts/runway/src/lib.rs` | Aeneas-friendly constitutional arithmetic + unit tests |
| Zero-import Wasm contract | `crates/contracts/agent/src/lib.rs` | `contract::program!` wrapper enforcing Spec 22 over `runway` |
| TypeScript SDK | `packages/kit/src/agent.ts` | Canonical CBOR codecs, verdict signer, and `IntentPlan` builders |
| Integration test suite | `packages/kit/src/agent.test.ts` | End-to-end `TestLedger` tests over `agent.wasm` and `account.wasm` |
