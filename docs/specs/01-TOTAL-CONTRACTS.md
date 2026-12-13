# 01 — Total, Verified Smart Contracts & Full-Stack ABI

**Status:** Draft Specification v0.1 (Implementation-Ready)  
**Depends On:** [00-ARCHITECTURE.md](00-ARCHITECTURE.md), Chronolog [`VERIFICATION.md`](file:///home/werg/chronolog/docs/VERIFICATION.md), [`LedgerProofV1.lean`](file:///home/werg/chronolog/specs/lean/LedgerProofV1.lean)  
**Owns Frozen CAS Formats:** `chronolog-ctir/v1`, `chronolog-abi/v1`  
**Upstream Hooks Consumed:** `UP-1` (`chronolog-wasm/v2`, `forbidFloats: true`, host intrinsics), `UP-4` (`FinalityTier`)  
**Scope:** Constitutional Lean 4 Total eDSL (`CTIR`), deterministic `CTIR → chronolog-wasm/v2` and `CTIR → riscv32im` lowering, static fuel and linearity analysis, `no_std` Safe Rust + `Charon`/`Aeneas` → Lean 4 pipeline, `nanoda-lean4.wasm` proof-carrying deployment in `$seals.specs`, unified `chronolog-abi/v1` full-stack codegen, TCB analysis, and formal verification acceptance gates.

---

## 1. Architecture Overview

`chronolog-ledger` splits contract authoring across **three rigor tiers** along Axis 3 of [00-ARCHITECTURE.md](00-ARCHITECTURE.md#2-three-orthogonal-sliding-scales), unified by **one on-log proof kernel** (`nanoda-lean4.wasm`), **one deterministic execution target** (`chronolog-wasm/v2` strict no-float profile), **one runtime Asset Kernel** (Spec 02), and **one full-stack interface schema** (`chronolog-abi/v1`):

1. **Primary Constitutional Language — Lean 4 Total eDSL (`CTIR` / `chronolog-ctir/v1`):**
   * Used for core constitutional modules: `$assets` policy extensions, `$staking` slashing/reward math, `$gov` timelocked upgrade gates, `$l2` bridge escrows, AMM/vault invariants, and high-value settlement partitions.
   * Syntactically total (zero `partial`, zero `unsafe`, zero unbounded loops, zero floats), linearly typed for `Bucket`/`VaultRef`/`Cap` handles, statically upper-bounded for fuel/stack/memory, and lowered by a minimal (~1.5k–2.5k LOC), deterministic, incrementally self-verifiable Lean 4 compiler directly to `chronolog-wasm/v2` (and to `riscv32im` / AIR-SSA for PQ STARK proofs in Spec 05).
2. **Secondary High-Stakes Language — `no_std` Safe Rust + `Charon` / `Aeneas` → Lean 4:**
   * Used for rich general-purpose ledger contracts (orderbooks, auctions, complex financial instruments, bridge codecs) where mainstream Rust ergonomics and crate reuse are desired without sacrificing machine-checked Lean 4 proofs.
   * Enforces `#![no_std]`, `#![forbid(unsafe_code)]`, `#![deny(clippy::float_arithmetic)]`, and a compile-time linearity lint (`chronolog-lincheck` over Charon LLBC). Extracted off-the-shelf via `Charon` + `Aeneas` into pure functional Lean 4 for totality and invariant proving, and compiled off-the-shelf via `rustc` to both `wasm32-unknown-unknown` (`chronolog-wasm/v2`) and `riscv32im` (PQ STARK zkVM).
3. **One On-Log Lean 4 Proof Kernel (`nanoda-lean4.wasm`):**
   * Both Lean `CTIR` and Rust+Aeneas produce standard Lean 4 NDJSON exports (`lean4export` 3.1.0), wrapped in Chronolog's existing `chronolog-proof-cert/v1` and checked inside fuel-metered `wasi-cas-v1` by Chronolog's bundled Rust `nanoda_lib` v0.4.33 kernel (`packages/verify/wasm/nanoda-lean4.wasm`, SHA-256 `7993c8176b250e7eec98c227026a77e44d3d7af376b0d030c3afeca24389fa52`, `NANODA_VERIFIER_REF`).
   * Enforced on-log via `$seals.specs` (`kind: 'lean-cert'`, `governance: 'sealed'`, `onRefuted: 'freeze'`, `requireVerifiable: true`) so even a compromised administrator cannot deploy an unproved or weakened contract upgrade.
4. **Full-Stack Integration (`QuickJS-NG` + `SQLite-CAS` + TypeScript `createLiveView`):**
   * Collaborative/eventual topics run in QuickJS-NG (`TopicKernel`) and UIs run in TypeScript (`createLiveView` + `FinalityTier`).
   * `chronolog-abi/v1` generates matching types, canonical CBOR codecs, finality-aware command builders, QuickJS cross-partition adapters (`Settled → Open` deterministic reads; `Open → Settled` structured intent envelopes respecting `settlement:cross_partition_write`), Rust handler traits, and Lean `CTIR` signatures from one source of truth.

```mermaid
flowchart TD
    ABI["chronolog-abi/v1 Schema (CAS)"]

    ABI --> Codegen["chronolog-abi-gen (Deterministic Codegen)"]
    Codegen --> TSUI["TypeScript UI Hooks (createLiveView + FinalityTier)"]
    Codegen --> QJS["QuickJS-NG App Adapters (Eventual <-> Settled Seam)"]
    Codegen --> RustStub["Rust Trait & Dispatcher Stubs"]
    Codegen --> LeanStub["Lean 4 CTIR Signatures & Obligation Stubs"]

    LeanStub --> CTIR["Lean 4 Total eDSL (chronolog-ctir/v1)"]
    CTIR --> StaticChecks["Static Linearity + Static Fuel/Stack + Access Checker"]
    StaticChecks --> LeanProofs["Lean 4 Proofs (Chronolog.Verified.<contract>.*)"]
    StaticChecks --> CTIREmit["Minimal Lean Emitter (CTIR -> wasm2 & riscv32im)"]

    RustStub --> RustSrc["no_std Safe Rust (chronolog-contract-rs)"]
    RustSrc --> Charon["Charon LLBC + chronolog-lincheck Linearity Pass"]
    Charon --> Aeneas["Aeneas -> Pure Functional Lean 4"]
    Aeneas --> LeanProofs
    RustSrc --> Rustc["Pinned rustc (wasm32 & riscv32im)"]

    LeanProofs --> Export["lean4export (NDJSON 3.1.0) + chronolog-proof-cert/v1"]
    Export --> Nanoda["nanoda-lean4.wasm (wasi-cas-v1, $seals.specs)"]

    CTIREmit --> Wasm2["chronolog-wasm-manifest/v2 (ledger-strict, no floats)"]
    Rustc --> Wasm2
    CTIREmit --> RiscV["riscv32im Guest ELF (Spec 05 PQ STARK zkVM)"]
    Rustc --> RiscV

    Nanoda --> SealGate["$reducers + $seals.specs On-Log Gate (governance: sealed)"]
    Wasm2 --> SealGate
    SealGate --> Runtime["TopicKernel + WasmSandbox + Asset Kernel (Spec 02)"]
```

---

## 2. Primary Constitutional Language — Lean 4 Total eDSL (`CTIR` / `chronolog-ctir/v1`)

`CTIR` (**Chronolog Total Intermediate Representation**) is an embedded domain-specific language hosted inside Lean 4 (pinned to Chronolog's Lean toolchain, currently `v4.36.0`). Authors write contracts in clean Lean 4 syntax via elaborator macros (`ctir_contract`), which desugar into a deeply embedded `CTIR.Module` value. Because every contract is simultaneously a first-class Lean 4 AST and executable via a total Lean reference interpreter (`CTIR.eval`), proofs are stated directly over the exact AST that gets serialized to `chronolog-ctir/v1` and lowered to `chronolog-wasm/v2`.

### 2.1 Syntactic Totality & Forbidden Constructs

A `CTIR.Module` is **syntactically total** by construction:

1. **Zero `partial` / `unsafe` / `implemented_by`:** The `ctir_contract` elaborator rejects any Lean definition marked `partial`, `unsafe`, or `@[extern]`, and the `CTIR` AST itself contains **no `while` loop, no unbounded `loop`, no general `goto`, and no indirect/dynamic function pointer calls** (`call_indirect` is never emitted).
2. **Bounded Iteration & Structural Recursion Only:**
   * Loops are exclusively `CStmt.forRange (var : VarId) (limit : CExpr) (staticCap : Nat) (body : CStmt)` where `staticCap` is a compile-time `Nat` constant (`1 ≤ staticCap ≤ 65_536`). At runtime the loop executes `min(eval(limit), staticCap)` iterations.
   * Internal helper calls (`CExpr.call fn args`) must form a **strictly acyclic call graph (DAG)** verified by `CTIR.checkAcyclic`, OR perform **structural recursion** on a single strictly decreasing finite `CData` parameter (maximum static depth `≤ 64`, bounded by ADT depth and verified against `WASM_MAX_CALL_DEPTH`).
3. **Zero Floating Point:** `CTIR.Ty` has no `f32` or `f64` variants. All fractional financial math uses `Dec18` (unsigned 256-bit fixed-point integer scaled by $10^{18}$) or explicit rational `mulDivFloor` / `mulDivCeil` over `U256`.
4. **Zero Unbounded Heap Growth & Zero Ambient I/O:** Strings/byte vectors/maps carry explicit compile-time capacity bounds (`maxLen : Nat`). The only external operations are the pinned `CTIR.Intrinsic` table mapping 1-to-1 to `chronolog-wasm/v2` host imports (Spec 02).

### 2.2 Exact `CTIR` Grammar & Lean 4 AST

```lean
namespace Chronolog.CTIR

abbrev Ident  := String        -- ASCII [a-zA-Z_][a-zA-Z0-9_]*, max 64 bytes
abbrev VarId  := Nat           -- SSA/local slot index
abbrev TypeId := Nat           -- index into Module.types
abbrev FnId   := Nat           -- index into Module.helpers

/-- Linear resource kinds enforced both statically (CTIR) and dynamically (Spec 02 Asset Kernel). -/
inductive LinearKind where
  | bucket (assetFilter : Option ByteArray)  -- None = polymorphic Bucket; Some id32 = pinned AssetId
  | vaultRef                                 -- Borrowed/scoped handle to an on-log Vault
  | cap (scope : String)                     -- Authorization capability token bound to ctx.can(scope)
  deriving Repr, DecidableEq

/-- Value & linear types in CTIR. Strictly zero floats, zero raw pointers, zero closures. -/
inductive CTy where
  | unit
  | bool
  | u64
  | u128
  | u256
  | dec18                                    -- Fixed-point U256 with implicit 10^18 denominator
  | bytes32                                  -- Fixed 32-byte digest / AssetId / LogId / AccountId
  | bytes (maxLen : Nat)                     -- Bounded byte buffer (0 < maxLen ≤ 65536)
  | address                                  -- 32-byte canonical actor / ML-DSA-65 pubkey hash
  | option (inner : CTy)                     -- Non-linear inner only (checked by wellFormedTy)
  | result (okTy : CTy) (errTy : CTy)
  | vec (elem : CTy) (maxLen : Nat)          -- Bounded homogeneous array (non-linear elem)
  | map (key : CTy) (val : CTy) (maxLen : Nat) -- Canonical sorted map (maxLen ≤ 4096)
  | named (id : TypeId)                      -- Struct or Enum declared in Module.types
  | linear (kind : LinearKind)               -- Affine/linear resource handle (non-copyable)
  deriving Repr, DecidableEq

/-- User-defined algebraic data types (non-recursive or bounded-depth finite ADTs). -/
inductive CTypeDecl where
  | structDecl (name : Ident) (fields : List (Ident × CTy))
  | enumDecl   (name : Ident) (variants : List (Ident × List CTy))
  deriving Repr, DecidableEq

/-- Pure total operators. Checked arithmetic explicitly produces Result/rejection on overflow. -/
inductive CUnOp where
  | boolNot | u64Clz | bytesLen | dec18FromU64 | u256FromU64 | u256FromU128
  deriving Repr, DecidableEq

inductive CBinOp where
  -- Comparisons (total, return bool)
  | eq | ne | lt | le | gt | ge
  -- Boolean & bitwise (total)
  | boolAnd | boolOr | bitAnd | bitOr | bitXor | shl | shr
  -- Checked arithmetic (return Result T ErrCode; never wrap silently)
  | checkedAdd | checkedSub | checkedMul | checkedDiv | checkedMod
  -- Saturating arithmetic (total)
  | satAdd | satSub
  -- Fixed-point Dec18 checked ops (scale 10^18; floor/ceil explicit)
  | dec18MulFloor | dec18MulCeil | dec18DivFloor | dec18DivCeil
  deriving Repr, DecidableEq

/-- Exact host intrinsics permitted under chronolog-wasm/v2 (UP-1 / Spec 02). -/
inductive CIntrinsic where
  -- Context & authority (read-only, pure in tx)
  | txActor                                  -- () -> address
  | txOpId                                   -- () -> bytes32
  | txTimeMs                                 -- () -> u64
  | txLogId                                  -- () -> bytes32
  | ctxCan (capability : String)             -- (actor : address) -> bool
  | ctxEffectId (slot : String)              -- (generation : u64) -> bytes32
  -- State KV inside declared access list (Spec 02)
  | stateGet (slotIdx : Nat)                 -- (key : bytes) -> option (bytes)
  | stateSet (slotIdx : Nat)                 -- (key : bytes, val : bytes) -> unit
  | stateDel (slotIdx : Nat)                 -- (key : bytes) -> unit
  -- Linear Asset Kernel (chronolog:asset, Spec 02)
  | assetWithdraw                            -- (vault : vaultRef, amount : u256) -> bucket
  | assetDeposit                             -- (vault : vaultRef, b : bucket) -> unit
  | assetSplit                               -- (b : bucket, amount : u256) -> (bucket × bucket)
  | assetMerge                               -- (b1 : bucket, b2 : bucket) -> bucket
  | assetMint                                -- (cap : cap, assetId : bytes32, amount : u256) -> bucket
  | assetBurn                                -- (cap : cap, b : bucket) -> unit
  | assetAmount                              -- (b : &bucket) -> u256  (read-only borrow, non-consuming)
  | assetIdOf                                -- (b : &bucket) -> bytes32 (read-only borrow, non-consuming)
  -- Wide math, crypto, Merkle & PQ ZK (UP-1 / Spec 02 / Spec 05)
  | math256MulDivFloor                       -- (a : u256, b : u256, denom : u256) -> result u256
  | math256MulDivCeil                        -- (a : u256, b : u256, denom : u256) -> result u256
  | sha256                                   -- (data : bytes) -> bytes32
  | mlDsa65Verify                            -- (pk : bytes, msg : bytes, sig : bytes) -> bool
  | merkleVerify                             -- (root : bytes32, proof : bytes) -> bool
  | zkVerifyStark                            -- (vkRef : bytes32, pubInputs : bytes, proof : bytes) -> bool
  deriving Repr, DecidableEq

/-- Pure value expressions (no linear handle consumption inside CExpr; borrows only). -/
inductive CExpr where
  | litUnit
  | litBool   (v : Bool)
  | litU64    (v : UInt64)
  | litU128   (hi lo : UInt64)
  | litU256   (w0 w1 w2 w3 : UInt64)         -- little-endian 64-bit limbs
  | litBytes32 (b : ByteArray)               -- invariant: b.size = 32
  | litBytes   (b : ByteArray)
  | var       (id : VarId)
  | unOp      (op : CUnOp) (e : CExpr)
  | binOp     (op : CBinOp) (lhs rhs : CExpr)
  | mkStruct  (typeId : TypeId) (fields : List CExpr)
  | getField  (e : CExpr) (fieldIdx : Nat)
  | mkEnum    (typeId : TypeId) (tag : Nat) (args : List CExpr)
  | vecNew    (elemTy : CTy) (maxLen : Nat)
  | vecGet    (v : CExpr) (idx : CExpr)      -- returns Option elemTy (never panics)
  | vecLen    (v : CExpr)
  | borrowRead (op : CIntrinsic) (handle : VarId) -- assetAmount / assetIdOf only
  deriving Repr

/-- Effectful / linear / structured control-flow statements. -/
inductive CStmt where
  | noop
  | seq       (s1 s2 : CStmt)
  | letVal    (dst : VarId) (ty : CTy) (rhs : CExpr)
  | letCall   (dsts : List VarId) (fn : FnId) (args : List VarId)
  | letIntr   (dsts : List VarId) (intr : CIntrinsic) (args : List VarId)
  | assign    (dst : VarId) (rhs : CExpr)    -- non-linear local slots only
  | ifElse    (cond : CExpr) (tBranch fBranch : CStmt)
  | matchEnum (scrut : CExpr) (typeId : TypeId) (arms : List (Nat × List VarId × CStmt))
  | forRange  (iterVar : VarId) (limit : CExpr) (staticCap : Nat) (body : CStmt)
  | require   (cond : CExpr) (errCode : String) -- deterministic atomic reject if !cond
  | reject    (errCode : String)             -- unconditional deterministic atomic reject
  | retOk     (results : List VarId)         -- normal return (all non-returned buckets MUST be consumed)
  deriving Repr

/-- Declared state key-access pattern bound into chronolog-abi/v1 and enforced by UP-1/Spec 02. -/
structure AccessDecl where
  slotIdx  : Nat
  topic    : Ident
  keyPrefix : ByteArray
  mode     : String                          -- "read" | "write" | "read-write"
  deriving Repr, DecidableEq

structure CHandler where
  name         : Ident
  kind         : String                      -- "command" | "query"
  params       : List (Ident × CTy)          -- includes explicit linear Bucket/Cap inputs
  returns      : List (Ident × CTy)          -- includes explicit linear Bucket outputs
  access       : List AccessDecl
  fuelCeiling  : Nat                         -- declared max fuel; staticFuelBound MUST be ≤ fuelCeiling
  body         : CStmt
  deriving Repr

structure CModule where
  name        : Ident
  abiHash     : String                       -- 64-hex SHA-256 of canonical chronolog-abi/v1
  types       : List CTypeDecl
  helpers     : List CHandler                -- pure/linear internal helpers (strict DAG)
  handlers    : List CHandler                -- exported command & query handlers
  deriving Repr

end Chronolog.CTIR
```

### 2.3 Static Cost, Stack & Memory Upper-Bound Analysis

Because `CTIR` has no unbounded loops and no unbounded recursion, an exact **worst-case execution cost** is decidably computable over the AST before compilation and verified against the runtime `chronolog-wasm/v2` cost model (`FuelMeter` in `@chronolog/materializer` + Spec 02 `CostSchedule`):

```lean
structure StaticBounds where
  maxWasmOps     : Nat   -- worst-case metered WASM instructions (including instrumentation overhead)
  maxHostFuel    : Nat   -- worst-case host intrinsic fuel under pinned CostSchedule
  maxCallDepth   : Nat   -- worst-case WASM call stack depth (MUST be ≤ WASM_MAX_CALL_DEPTH)
  maxArenaBytes  : Nat   -- worst-case bump-arena allocation (MUST be ≤ manifest.maxMemoryBytes)
  deriving Repr, DecidableEq
```

**Recurrence Rules (`staticBounds : CModule → CStmt → StaticBounds`):**

| `CStmt` Construct | `maxWasmOps` | `maxHostFuel` | `maxCallDepth` | `maxArenaBytes` |
| :--- | :--- | :--- | :--- | :--- |
| `noop` / `reject` / `retOk` | `K_ctrl` | `0` | `0` | `0` |
| `seq s1 s2` | `ops(s1) + ops(s2)` | `host(s1) + host(s2)` | `max(d(s1), d(s2))` | `mem(s1) + mem(s2)` |
| `letVal` / `assign` / `require` | `opsExpr(e) + K_bind` | `0` | `0` | `allocSize(ty)` |
| `ifElse c t f` | `opsExpr(c) + K_br + max(ops(t), ops(f))` | `max(host(t), host(f))` | `max(d(t), d(f))` | `max(mem(t), mem(f))` |
| `matchEnum s _ arms` | `opsExpr(s) + K_tbl + max_i(ops(arm_i))` | `max_i(host(arm_i))` | `max_i(d(arm_i))` | `max_i(mem(arm_i))` |
| `forRange _ lim cap body` | `opsExpr(lim) + K_loop + cap * (ops(body) + K_iter)` | `cap * host(body)` | `d(body)` | `cap * mem(body)` |
| `letCall _ fn _` | `K_call + ops(fn)` | `host(fn)` | `1 + d(fn)` | `mem(fn)` |
| `letIntr _ intr _` | `K_intr` | `intrinsicFuel(intr, argMaxSizes)` | `1` | `intrinsicOutBytes(intr)` |

**Pairing with Runtime `chronolog-wasm/v2` Metering:**
1. The compiler computes `b := staticBounds mod handler.body` and total `staticFuelBound := ceil(b.maxWasmOps / WASM_INSTRUCTIONS_PER_FUEL) + b.maxHostFuel`.
2. **Compile-time gate:** Compilation refuses the module if `staticFuelBound > handler.fuelCeiling`, `b.maxCallDepth > WASM_MAX_CALL_DEPTH`, or `b.maxArenaBytes > manifest.maxMemoryBytes`.
3. **Manifest commitment:** `staticFuelBound`, `maxCallDepth`, and `maxArenaBytes` are written into `chronolog-wasm-manifest/v2` (`staticBounds` field, Spec 02) and mirrored in `chronolog-abi/v1` (`commands[*].fuelCeiling`).
4. **Runtime defense-in-depth:** `WasmSandbox` STILL instruments and meters every executed instruction via `FuelMeter` and `WASM_DEPTH_GLOBAL_EXPORT` (Spec 02 / `UP-1`). Static bounds guarantee that a well-budgeted constitutional contract will **never** spuriously fail with `vm:fuel_exhausted` or `vm:stack_exhausted`, while runtime metering guarantees DoS safety even if a compiler bug existed.

### 2.4 Linear Resource Discipline in `CTIR`

Linear asset safety (`Bucket`, `VaultRef`, `Cap`) is enforced at **two independent layers**: statically in Lean 4 before WASM emission, and dynamically in the runtime Asset Kernel (Spec 02).

#### Linear Context & Typing Rules

Define the linear context `LinCtx := Std.HashMap VarId LinearKind` (or sorted association list `List (VarId × LinearKind)` for decidable equality and proofs). A variable in `LinCtx` represents a **live, unconsumed linear handle**.

Every `CStmt` is checked by the decidable static analyzer:

```lean
inductive LinError where
  | useAfterMove       (v : VarId)
  | duplicateConsume   (v : VarId)
  | unconsumedBucket   (v : VarId)
  | branchMismatch     (left right : List (VarId × LinearKind))
  | loopLeakOrConsume  (before after : List (VarId × LinearKind))
  | illegalReassign    (v : VarId)
  | wrongHandleKind    (v : VarId) (expected actual : LinearKind)
  deriving Repr, DecidableEq

/-- Abstract post-state of linearity checking: either normal exit with Γ_out, or guaranteed abort (reject). -/
inductive LinPost where
  | live  (ctx : LinCtx)
  | abort                  -- reached via `reject`; Asset Kernel atomically rolls back all handles
  deriving Repr, DecidableEq
```

**Static Linearity Rules (`checkLinearity : CStmt → LinCtx → Except LinError LinPost`):**
1. **No aliasing / no copying:** `CExpr.var v` is forbidden if `v ∈ Γ` (linear handles cannot be placed in pure expressions, structs, vectors, or reassigned via `assign`). Only `CExpr.borrowRead` (`assetAmount`, `assetIdOf`) may inspect `v ∈ Γ` without removing it from `Γ`.
2. **Intrinsic consumption & production:**
   * `assetWithdraw [vRef, amt] → [b]`: borrows `vRef` (`vaultRef ∈ Γ`), inserts fresh `b ↦ bucket _` into `Γ`.
   * `assetDeposit [vRef, b] → []`: borrows `vRef`, **removes** `b` from `Γ` (errors with `useAfterMove` if `b ∉ Γ`).
   * `assetSplit [b, amt] → [b1, b2]`: **removes** `b` from `Γ`, inserts fresh `b1, b2`.
   * `assetMerge [b1, b2] → [bOut]`: requires `b1 ≠ b2`, **removes** both `b1` and `b2` from `Γ`, inserts `bOut`.
   * `assetMint [cap, assetId, amt] → [b]`: borrows `cap`, inserts fresh `b ↦ bucket (some assetId)`.
   * `assetBurn [cap, b] → []`: borrows `cap`, **removes** `b` from `Γ`.
3. **Control-flow join:**
   * `ifElse c t f`:
     * If both branches return `.abort`, result is `.abort`.
     * If one branch returns `.abort` and the other `.live Γ'`, result is `.live Γ'` (matching `require` / guard patterns where the error branch rolls back atomically).
     * If both return `.live Γ_t` and `.live Γ_f`, **require `Γ_t = Γ_f`** (exact same live linear handles, otherwise `LinError.branchMismatch`).
   * `matchEnum`: generalizes `ifElse` across all non-aborting arms.
4. **Loop invariance:**
   * `forRange _ _ _ body`: checking `body` from `Γ` MUST yield either `.abort` or `.live Γ'` with **`Γ' = Γ`** (a loop may temporarily withdraw/split/deposit/merge buckets inside an iteration, or replace a bucket handle only via a dedicated accumulator slot with identical `VarId` and `LinearKind`, but can never leak a fresh bucket per iteration).
5. **Handler Exit Discipline (`retOk results`):**
   * Remove all linear handles explicitly declared in `handler.returns` from `Γ` (verifying exact `LinearKind` match and uniqueness).
   * After removing returned handles, **every remaining entry in `Γ` MUST NOT be a `LinearKind.bucket`** (borrowed `vaultRef` / `cap` inputs expire automatically at frame exit; any remaining `bucket` triggers `LinError.unconsumedBucket`).

Because `CTIR` also exposes a **shallowly indexed Lean monad** `LinM (Γ_in Γ_out : List LinearKind) α` for ergonomics in the `ctir_contract` DSL, authors get immediate IDE red-squiggles in Lean 4 on any linear bug, and the compiler independently re-runs `checkLinearity` on the canonical `CModule` AST before serialization.

### 2.5 Canonical CBOR Serialization (`chronolog-ctir/v1`)

Every compiled `CTIR.Module` is serialized as **canonical CBOR** (`@chronolog/canonical`, RFC 8949 deterministic encoding, sorted integer map keys) and stored in CAS (`cas:sha256-<64-hex>`):

| CBOR Key | Field Name | Type | Constraints |
| :---: | :--- | :--- | :--- |
| `0` | `format` | `tstr` | Exact string `"chronolog-ctir/v1"` |
| `1` | `ctirVersion` | `uint` | `1` |
| `2` | `name` | `tstr` | Contract identifier (`1..64` ASCII) |
| `3` | `abiHash` | `bstr(32)` | SHA-256 of canonical `chronolog-abi/v1` CAS node |
| `4` | `types` | `array<CTypeDecl>` | Canonical tagged CBOR array (index = `TypeId`) |
| `5` | `helpers` | `array<CHandler>` | Topologically ordered internal helpers (index = `FnId`) |
| `6` | `handlers` | `array<CHandler>` | Lexicographically sorted by `name` |
| `7` | `staticBounds` | `map<tstr, StaticBounds>` | Sorted by handler name; verified at load/build time |
| `8` | `compilerVersion` | `tstr` | Pinned `ctir-compiler` semver tag |

* `ctirRef := cas:sha256-<sha256(cborBytes)>` is the exact input committed into `chronolog-drv/v2` and bound into `chronolog-proof-cert/v1`.
* Deserialization (`decodeCTIR`) is total and rejects trailing bytes, non-canonical CBOR map ordering, unknown tags, out-of-range `TypeId`/`FnId`/`VarId`, cyclic helpers, failed `checkLinearity`, or invalid `staticBounds`.

### 2.6 Deterministic Lowering: `CTIR → chronolog-wasm/v2`

Inspired by Verity's minimal auditable compiler philosophy, the `CTIR → chronolog-wasm/v2` backend (`packages/ctir-compiler` in pure Lean 4, ~1,500–2,500 LOC) is a **single-pass, zero-GC, zero-LLVM, deterministic binary WASM emitter**.

#### Target WASM Subset (`chronolog-wasm/v2`, Profile `'ledger-strict'`)
* **MVP + Sign-Extension + Bulk Memory (`memory.copy`, `memory.fill`) ONLY.**
* **Strictly Forbidden:** `f32`, `f64`, all floating-point opcodes (enforced by `wasm2:float_forbidden`), `v128`/SIMD, reference types, GC, tail calls, threads/atomics, multiple memories, `call_indirect`, `memory.grow` inside handlers (fixed initial = max memory pages derived from `staticBounds.maxArenaBytes`).
* **Zero Floating Point Proof:** By construction, the emitter's `WasmInstr` inductive datatype in Lean 4 **does not even include `f32`/`f64` constructors**, making emission of a float opcode a Lean type error.

#### Linear Memory Layout (Fixed, Deterministic Bump Arena)
```
0x00000000 .. 0x00000FFF (  4 KiB): Reserved guard / canonical static constants & error strings
0x00001000 .. 0x00010FFF ( 64 KiB): ABI I/O Envelope Buffer (CBOR input tx / CBOR output state & receipt)
0x00011000 .. 0x00011FFF (  4 KiB): Scratch workspace for U256/Dec18 (4x i64) & 32-byte crypto buffers
0x00012000 .. ARENA_END            : Deterministic bump-allocated frame arena (reset per invocation)
```

* Because `WasmSandbox` instantiates fresh linear memory per invocation, **no garbage collector and no `free()` allocator are needed**. Every `bytes`, `vec`, `struct`, and `enum` allocates contiguously by incrementing a single `i32` WASM global `$arena_ptr` with a static bounds check (`$arena_ptr + size > ARENA_LIMIT → unreachable`, proved unreachable by `staticBounds.maxArenaBytes`).

#### Type & Operation Lowering Table

| `CTIR` Type / Op | WASM Representation | Lowering Details |
| :--- | :--- | :--- |
| `unit` | `∅` (0 locals) | Erased. |
| `bool` | `i32` (`0` or `1`) | Canonicalized boolean ops. |
| `u64` | `i64` | Checked ops use explicit overflow guard (`i64.lt_u` for add, widening check for mul) → branch to `$reject_overflow` (`ledger:supply_overflow` / `ledger:insufficient_balance`). |
| `u128` | Two `i64` locals `(lo, hi)` | Inline carry/borrow for add/sub; `chronolog:math256` host intrinsic for mul/div. |
| `u256` / `dec18` | 32-byte aligned arena pointer (`i32`) | Calls `chronolog:math256` host intrinsics (`add256`, `sub256`, `mul256`, `div256`, `muldiv256_floor`, `muldiv256_ceil`, `cmp256`), guaranteeing uniform gas cost & zero overflow UB. |
| `bytes32` / `address` | 32-byte aligned arena pointer (`i32`) | Constant-time 4× `i64` equality comparison. |
| `linear (bucket\|vaultRef\|cap)` | Opaque `i32` handle | Passed strictly to `chronolog:asset` host imports; zero arithmetic permitted on handle value. |
| `forRange iter lim cap body` | `block $brk (loop $lp ...)` | Emits `effective_lim = min(lim, cap)` before loop entry; strictly monotone `i32` counter `$i < $effective_lim`. |
| `require cond errCode` | `if (!cond) { write_reject(errCode); return -1; }` | Writes static interned UTF-8 error code from `0x0000..0x0FFF` into output buffer and returns negative status; `TopicKernel` + Asset Kernel roll back atomically. |

#### Exported `chronolog-wasm/v2` Entrypoints
Every emitted module exports exactly:
* `memory` (fixed `min = max = ceil(totalBytes / 65536)` pages)
* `chronolog_abi_version() -> i32` (returns `2`)
* `chronolog_alloc(len: i32) -> i32` (allocates inside ABI I/O buffer; rejects if `len > 65536`)
* `chronolog_reduce(in_ptr: i32, in_len: i32) -> i64` (returns packed `(out_ptr << 32) | out_len` on success or `0` on deterministic rejection written to fixed reject slot)
* `chronolog_query(in_ptr: i32, in_len: i32) -> i64` (read-only dispatch; never calls `stateSet`/`asset*` mutators)
* `chronolog_describe() -> i64` (returns pointer+len to embedded `abiHash` + handler table metadata)

#### Incremental Self-Verification Roadmap (Lean 4)
Rather than requiring a multi-year CompCert-scale compiler proof on Day 1, the ~2k LOC Lean emitter is structured for **incremental mechanization**:
* **Stage 1 (Launch — Required for v1 Mainnet):**
  * Total Lean `CTIR.eval` reference semantics + verified `checkLinearity` soundness theorem + verified `staticBounds` termination proof + deterministic bit-exact WASM emission + exhaustive **differential fuzzing** (`CTIR.eval` vs `WasmSandbox(compileCTIR(m))` across 10,000+ randomized states/txs per contract).
* **Stage 2 (Expression & Linear Erasure Verification):**
  * Formal Lean proof of `compileExpr` preservation for `U64`/`U128`/`U256`/`Dec18` checked arithmetic and `bytes32` comparisons against a formal WASM core semantics (`WasmCore.step` in Lean 4), plus proof that `compileModule` emits zero float instructions (`wasm2:float_forbidden` impossibility theorem).
* **Stage 3 (End-to-End Compiler Simulation Theorem):**
  * Full forward simulation theorem in Lean 4:
    `∀ m s tx, wfModule m → WasmCore.run (compileCTIR m) (encodeState s) (encodeTx tx) = encodeOutcome (CTIR.eval m s tx)`
    discharging even the 2k LOC emitter from the TCB!

### 2.7 Secondary Lowering: `CTIR → riscv32im` & STARK-Friendly SSA (Spec 05)

To prove state transitions or shielded invariants in the post-quantum STARK zkVM (Spec 05) without maintaining a second contract implementation, the exact same `chronolog-ctir/v1` AST lowers via two paths:

1. **`CTIR → riscv32im` (General zkVM Guest):**
   * Lowered via either a ~1.5k LOC direct `CTIR → RV32IM` assembler (no floats, no `M`-extension division by zero, fixed static stack/arena matching the WASM layout) OR deterministic `CTIR → no_std Rust` source emission compiled with pinned `rustc --target riscv32im-unknown-none-elf`.
   * Host intrinsics (`chronolog:asset`, `chronolog:math256`, `chronolog:merkle`, `sha256`, `mlDsa65Verify`) lower to pinned zkVM `ECALL` syscalls matching Spec 05's precompile table (`Poseidon2` / `SHA-256` / `ML-DSA-65` / `U256` chips).
2. **`CTIR → Bounded AIR-SSA` (Direct `clean`/`zkLean` Circuit Extraction):**
   * For hot constitutional predicates (e.g., shielded note conservation, bridge packet Merkle check, validator vote threshold), bounded `forRange` loops unroll statically into a finite straight-line SSA over `U64`/`U256`/`Bytes32`, which exports directly to `clean`/`zkLean` constraints (Spec 05) with machine-checked correspondence to `CTIR.eval`.

### 2.8 Proof-Carrying Deployment Pipeline (`chronolog-drv/v2` + `chronolog-proof-cert/v1` + `$seals.specs`)

`CTIR` integrates **with zero breaking changes** into Chronolog's existing `chronolog-proof-cert/v1`, `chronolog-verify-result/v1`, `nanoda-lean4.wasm`, and `$seals.specs` machinery (`packages/records/src/verification-objects.ts`, `packages/verify/src/lean.ts`, `packages/protocol/src/seals-schema.ts`).

#### Standard Proof Obligations (`Chronolog.Verified.<contract>.*`)
Every constitutional `CTIR` contract MUST export and prove the following theorems (no `sorryAx`; only `DEFAULT_ALLOWED_LEAN_AXIOMS = ['Classical.choice', 'Quot.sound', 'propext']`):

| Theorem Name | Formal Property Stated in Lean 4 |
| :--- | :--- |
| `Chronolog.Verified.<contract>.contractHash` | `def : String := "<64-hex>"` — SHA-256 of canonical `chronolog-abi/v1` + obligation contract descriptor (immutable across contract-preserving upgrades). |
| `Chronolog.Verified.<contract>.bodyHash` | `def : String := "<64-hex>"` — SHA-256 binding exact `ctirRef` (`chronolog-ctir/v1`), `wasmManifestRef` (`chronolog-wasm-manifest/v2`), and `buildDrvRef` (`chronolog-drv/v2`). |
| `Chronolog.Verified.<contract>.conservationOfValue` | For every handler invocation returning `Outcome.ok`, the sum of every `AssetId` across all vaults + output buckets equals the sum across pre-state vaults + input buckets + authorized `mint` − authorized `burn`. |
| `Chronolog.Verified.<contract>.authorizationSound` | Any state mutation or privileged `Cap` action (`mint`, `burn`, `recall`, admin parameter update) implies `ctx.can(requiredCap, tx.actor) = true` (or valid `Cap` handle). |
| `Chronolog.Verified.<contract>.noOverflowOrTrap` | Checked arithmetic never wraps silently; overflow/underflow deterministically yields `Outcome.err "ledger:supply_overflow"` or `"ledger:insufficient_balance"` without mutating state. |
| `Chronolog.Verified.<contract>.terminationAndFuelBound` | Every handler terminates in `≤ staticFuelBound` fuel units and `≤ WASM_MAX_CALL_DEPTH` call depth on all well-formed inputs. |
| `Chronolog.Verified.<contract>.linearConsumption` | Static linearity passes (`checkLinearity = .ok`) and every `Outcome.ok` leaves zero dangling `Bucket` handles (`liveBuckets(post) = returnedBuckets`). |
| `Chronolog.Verified.<contract>.accessListSound` | Every `stateGet`/`stateSet`/`stateDel` key touched during evaluation matches an `AccessDecl` declared in the handler's `chronolog-abi/v1` entry. |

#### Cryptographic Binding Chain (Build + Proof + On-Log Seal)

1. **Source & Build Derivation (`chronolog-drv/v2`):**
   * Store canonical `chronolog-ctir/v1` AST blob in CAS → `ctirRef`.
   * Store canonical `chronolog-abi/v1` schema blob in CAS → `abiRef`.
   * Create a reproducible, `verifiable: true` `chronolog-drv/v2` build derivation (`buildDrvRef`) pinned to `ctirBuilderEngineRef` (`chronolog-verify-engine/v1` / `chronolog-builder/v1` pinning the exact `ctir-compiler` WASI binary hash) with input `src: ctirRef` producing `wasmManifestRef` (`chronolog-wasm-manifest/v2`, linking the exact `chronolog-wasm/v2` binary blob).
2. **Proof Certificate (`chronolog-proof-cert/v1`):**
   ```json
   {
     "format": "chronolog-proof-cert/v1",
     "translatorRef": "cas:sha256-<ctir-extractor-engine-hash>",
     "srcRef": "cas:sha256-<ctir-source-tree-or-ctir-node>",
     "exportName": "escrow_v1",
     "contractHash": "<64-hex sha256(canonical abi + obligations)>",
     "bodyLeanRef": "cas:sha256-<deterministic-CTIR-body-lean-blob>",
     "leanExportRef": "cas:sha256-<lean4export-3.1.0-ndjson-blob>",
     "axioms": ["Classical.choice", "Quot.sound", "propext"],
     "theorems": [
       "Chronolog.Verified.escrow_v1.accessListSound",
       "Chronolog.Verified.escrow_v1.authorizationSound",
       "Chronolog.Verified.escrow_v1.conservationOfValue",
       "Chronolog.Verified.escrow_v1.linearConsumption",
       "Chronolog.Verified.escrow_v1.noOverflowOrTrap",
       "Chronolog.Verified.escrow_v1.terminationAndFuelBound"
     ]
   }
   ```
3. **Kernel Verification (`nanoda-lean4.wasm` inside `wasi-cas-v1`):**
   * `createLeanCertDerivationRunner` evaluates the `chronolog-drv/v2` verification derivation (`fn: NANODA_VERIFIER_REF`), checking:
     * Stage A: Re-extracts `contractHash` and `bodyHash` (linking `ctirRef` + `abiRef` + `wasmManifestRef`) from `srcRef` and verifies byte-for-byte match against `cert.bodyLeanRef` and `cert.contractHash`.
     * Stage B: Runs `nanoda-lean4.wasm` under `DEFAULT_NANODA_MAX_FUEL = 2_000_000_000` and `DEFAULT_NANODA_MAX_MEMORY_BYTES = 64 MiB` with `/inputs/cert/theorems.txt` containing `ALLOWED_AXIOM` lines, `BIND_CONST Chronolog.Verified.<sym>.contractHash <hex>`, `BIND_CONST Chronolog.Verified.<sym>.bodyHash <hex>`, and every required theorem name.
   * Emits canonical `chronolog-verify-result/v1` (`kind: 'lean-cert'`, `verdict: 'proved'`).
4. **Constitutional On-Log Seal (`$seals.specs`):**
   ```json
   {
     "escrow": {
       "constitutional-lean": {
         "kind": "lean-cert",
         "specRef": "cas:sha256-<immutable-contractRef>",
         "engineRef": "cas:sha256-<NANODA_VERIFIER_REF>",
         "buildEngineRef": "cas:sha256-<ctir-compiler-wasi-engine-ref>",
         "obligations": [
           "Chronolog.Verified.escrow_v1.accessListSound",
           "Chronolog.Verified.escrow_v1.authorizationSound",
           "Chronolog.Verified.escrow_v1.conservationOfValue",
           "Chronolog.Verified.escrow_v1.linearConsumption",
           "Chronolog.Verified.escrow_v1.noOverflowOrTrap",
           "Chronolog.Verified.escrow_v1.terminationAndFuelBound"
         ],
         "requireVerifiable": true,
         "governance": "sealed",
         "onRefuted": "freeze",
         "verifierKeys": ["<3904-hex-mldsa65-pk-1>", "<3904-hex-mldsa65-pk-2>", "..."],
         "threshold": 2
       }
     }
   }
   ```
   * **Enforcement:** `TopicKernel` immediately rejects any `$reducers` deployment or upgrade to topic `escrow` lacking a `verifiable: true` build derivation matching `buildEngineRef` and a `verdict: 'proved'` `chronolog-verify-result/v1` covering every required obligation. Any upheld refutation in `$builders` (or pinned verifier threshold) immediately freezes writes to the topic (`verification_refuted`), and `$seals` monotonically forbids weakening (`seal_cannot_weaken`).

---

## 3. Secondary High-Stakes Language — `no_std` Safe Rust + `Charon` / `Aeneas` → Lean 4

For general-purpose high-stakes contracts where developers want Rust's type system, pattern matching, and ecosystem tooling while retaining **machine-checked Lean 4 proofs** verified on-log by `nanoda-lean4.wasm`, `chronolog-ledger` provides a pinned `no_std` Safe Rust pipeline.

### 3.1 Mandatory Crate Rules & Reproducible Build Profile

Every verified Rust contract crate MUST enforce the following crate-root attributes (also enforced mechanically by `chronolog-rust-check` during build derivation):

```rust
#![no_std]
#![forbid(unsafe_code)]
#![deny(
    clippy::float_arithmetic,
    clippy::float_cmp,
    clippy::float_cmp_const,
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    clippy::integer_division,
    clippy::modulo_arithmetic,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::todo,
    clippy::unimplemented,
    clippy::unreachable,
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    clippy::cast_possible_wrap,
    unused_must_use
)]
```

**Additional Hard Constraints:**
1. **No `std`, no `alloc` unbounded growth by default:** Contracts run over a fixed-capacity bump/static arena (`chronolog-contract-rs` bounded `FixedVec<T, N>` / `FixedMap<K, V, N>`). If `alloc` is enabled for CBOR decoding, it is backed by a fixed-size deterministic bump allocator capped at `manifest.maxMemoryBytes`.
2. **Checked Arithmetic Only:** All `u64`/`u128`/`U256`/`Dec18` operations use `.checked_add()`, `.checked_sub()`, `.checked_mul()`, `.checked_div()`, or `.saturating_*()`, mapping `None` to `Err(ContractError::SupplyOverflow)` (`ledger:supply_overflow`) or `Err(ContractError::InsufficientBalance)` (`ledger:insufficient_balance`).
3. **Deterministic Toolchain & Build Flags:**
   * Pinned `rust-toolchain.toml` (exact Rust version + `wasm32-unknown-unknown` + `riscv32im-unknown-none-elf` targets).
   * Mandatory `RUSTFLAGS`:
     ```text
     --remap-path-prefix=/build=src
     -C opt-level=z
     -C lto=fat
     -C codegen-units=1
     -C panic=abort
     -C strip=symbols
     -C target-feature=-simd128,-relaxed-simd,-reference-types,-multivalue
     ```
   * **Post-compile Strict WASM Audit:** The builder inspects every bytecode section of the emitted `.wasm` and aborts if any `f32`/`f64` type or instruction appears (`wasm2:float_forbidden`), if any non-`chronolog:*` import appears, or if `memory` lacks a finite `max` page count.

### 3.2 `chronolog-contract-rs` SDK & Compile-Time Linearity Enforcement

Rust's affine type system prevents **duplication** (no `Copy`/`Clone`) natively, but Rust allows **implicit drop** (weakening). `chronolog-contract-rs` closes that gap using two complementary mechanisms:

#### Affine Linear Handle Types
```rust
#[must_use = "Bucket is a linear asset handle and MUST be deposited, burned, merged, or returned"]
#[chronolog_attr::linear_asset]
pub struct Bucket {
    handle: u32, // private; cannot be forged, copied, cloned, or inspected as raw integer
}

#[must_use]
pub struct VaultRef {
    handle: u32,
}

#[must_use]
pub struct Cap {
    handle: u32,
}

impl Bucket {
    /// Non-consuming read-only inspection via chronolog:asset intrinsic.
    pub fn amount(&self) -> U256 { /* host::asset_amount(self.handle) */ }
    pub fn asset_id(&self) -> Bytes32 { /* host::asset_id_of(self.handle) */ }

    /// Consumes `self`, returning two fresh linear buckets summing to `self.amount()`.
    pub fn split(self, amount: U256) -> Result<(Bucket, Bucket), ContractError> { /* ... */ }

    /// Consumes both buckets (must share AssetId), returning one combined bucket.
    pub fn merge(self, other: Bucket) -> Result<Bucket, ContractError> { /* ... */ }

    /// Consumes `self` into an on-log Vault.
    pub fn deposit_into(self, vault: &VaultRef) -> Result<(), ContractError> { /* ... */ }

    /// Consumes `self` with an authorized burn Cap.
    pub fn burn(self, cap: &Cap) -> Result<(), ContractError> { /* ... */ }
}
```

#### Compile-Time "Must-Move" Linearity Checker (`chronolog-lincheck`)
Rust does not natively reject `drop(bucket)` at compile time. Therefore `chronolog-ledger` provides **two static checks** (backed by the Spec 02 runtime Asset Kernel as a third defense):

1. **IDE / Fast Feedback (`dylint` / Clippy lint `chronolog_linear_drop`):** Flags any implicit `Drop` of a type annotated `#[chronolog_attr::linear_asset]` on a non-error path during `cargo check`.
2. **Authoritative Build Gate (`chronolog-lincheck` over Charon LLBC):**
   * Runs directly on the **Charon LLBC (Low-Level Borrow Calculus)** MIR emitted for Aeneas!
   * Inspects every basic block of every handler and helper function:
     * Any `Statement::Drop(place)` where `type_of(place)` is a `#[linear_asset]` type (`Bucket` or struct/tuple containing `Bucket`) MUST ONLY be reachable on a path that **unconditionally terminates in `Result::Err(_)`** (where the runtime Asset Kernel atomically rolls back the transaction).
     * Any `Drop` on a path that can reach `Result::Ok(_)` is a **hard compile-time error** (`ERR_LINEAR_DROP_ON_OK_PATH`).
     * `core::mem::forget` and `core::mem::ManuallyDrop` on `#[linear_asset]` types are statically banned in LLBC (`ERR_LINEAR_FORGET_FORBIDDEN`).
   * Because `chronolog-lincheck` operates on Charon's exact MIR, it is immune to syntactic aliasing tricks (e.g., stuffing a `Bucket` inside an `Option<Bucket>` or tuple and dropping the wrapper).

### 3.3 `Charon` + `Aeneas` → Lean 4 Extraction & AI-Assisted Proof Pipeline

```mermaid
flowchart LR
    Crate["no_std Rust Crate (srcRef in CAS)"]
    Crate --> Charon["charon cargo --preset=aeneas"]
    Charon --> LLBC["Canonical LLBC IR"]
    LLBC --> LinCheck["chronolog-lincheck (Must-Move Gate)"]
    LLBC --> Aeneas["aeneas -backend lean"]
    Aeneas --> GenLean["Extracted Pure Lean 4 (Contract.lean)"]
    GenLean --> Proofs["Proofs.lean (Human or AI Tactic Prover)"]
    Proofs --> LeanC["lean4 + lean4export (3.1.0)"]
    LeanC --> Cert["chronolog-proof-cert/v1"]
    Cert --> Nanoda["nanoda-lean4.wasm (On-Log Kernel)"]
```

1. **Deterministic Extraction (`Charon` + `Aeneas`):**
   * `charon` (pinned commit/binary in `translatorRef`) extracts Rust MIR into deterministic LLBC.
   * `aeneas -backend lean` translates pure safe Rust (including `&mut` borrows via functional backward functions) into pure Lean 4 definitions in Aeneas's state-error monad:
     ```lean
     inductive Aeneas.Std.Result (α : Type u) where
       | ok   : α → Result α
       | fail : Error → Result α   -- panic / overflow / OOB
       | div  : Result α           -- non-termination
     ```
   * The `chronolog-contract-rs` host intrinsics (`chronolog:asset`, `chronolog:math256`, `chronolog:state`) map to a pinned **Aeneas Lean 4 axiomatic/functional prelude** (`Chronolog.Aeneas.Prelude`) sharing the exact same pure mathematical state & Asset Kernel model used by `CTIR.eval`.
2. **Proving Totality & Invariants in Lean 4:**
   * **Panic-freedom & Termination (Totality):** Prove that for all valid inputs, the Aeneas-extracted handler never returns `Result.fail` or `Result.div`:
     ```lean
     theorem Chronolog.Verified.orderbook_v1.noOverflowOrTrap
         (s : State) (tx : Tx) (hwf : State.wf s) :
         ∃ outcome, Orderbook.reduce s tx = Aeneas.Std.Result.ok outcome
     ```
     (Where `outcome` is `ContractOutcome.ok nextState receipts` or `ContractOutcome.err code` — an explicit, clean deterministic rejection rather than a Rust panic or divergence!)
   * **Domain Invariants:** Prove `conservationOfValue`, `authorizationSound`, `linearConsumption`, and `accessListSound` over `Orderbook.reduce` under namespace `Chronolog.Verified.<contract>.*`.
   * **AI-Assisted Proving Compatibility:** Because proofs are written in standard Lean 4 (`omega`, `bv_decide`, `simp`, `aesop`, or LLM-synthesized tactic proofs) and **independently re-checked by `nanoda-lean4.wasm`** inside `wasi-cas-v1`, an AI prover adds **zero** to the TCB: an invalid or `sorry`-tainted AI proof is deterministically rejected by `nanoda-lean4.wasm`.
3. **Certificate Binding (`chronolog-proof-cert/v1`):**
   * `translatorRef`: CAS ref of a `chronolog-verify-engine/v1` pinning exact `charon`, `aeneas`, `chronolog-lincheck`, and `Chronolog.Aeneas.Prelude` SHA-256 digests.
   * `srcRef`: CAS tree ref of the Rust crate (`Cargo.toml`, `Cargo.lock`, `src/**`).
   * `contractHash`: SHA-256 of canonical `chronolog-abi/v1` + required theorem list.
   * `bodyLeanRef`: CAS blob of the deterministic `Chronolog.Verified.<contract>` header binding `contractHash` and `bodyHash = sha256(srcRef || llbcHash || aeneasOutputHash || wasmManifestRef)`.
   * `leanExportRef`: `lean4export` 3.1.0 NDJSON checked by `nanoda-lean4.wasm`.

### 3.4 Dual-Target Off-the-Shelf Compilation (`wasm32` + `riscv32im`)

One single `chronolog-contract-rs` crate compiles cleanly to both execution environments via a thin `#[cfg]` HAL inside `chronolog-contract-rs`:

| Target | Cargo Triple | Host Intrinsic Backend | Output Artifact | Consumer |
| :--- | :--- | :--- | :--- | :--- |
| **On-Log Execution** | `wasm32-unknown-unknown` | `extern "C"` imports from `chronolog:asset`, `chronolog:math256`, `chronolog:merkle`, `chronolog:zk`, `chronolog:state` | `chronolog-wasm-manifest/v2` (`abi: 'chronolog-wasm/v2'`, profile `'ledger-strict'`) | `WasmSandbox` / `TopicKernel` (Spec 02) |
| **PQ STARK zkVM** | `riscv32im-unknown-none-elf` | Deterministic zkVM `ecall` ABI matching Spec 05 precompile table | Pinned RV32IM ELF + `chronolog-stark-vk/v1` program digest | Plonky3 + WHIR Prover / Verifier (Spec 05) |

Both artifacts are built via reproducible `chronolog-drv/v2` derivations referencing the **exact same `srcRef`**, and the dual-target differential test suite (Section 6.2) verifies identical outputs across both targets.

---

## 4. Unified Full-Stack Interface Schema (`chronolog-abi/v1`)

`chronolog-abi/v1` is the single canonical contract interface schema connecting constitutional Lean `CTIR` contracts, `no_std` Rust contracts, QuickJS-NG collaborative reducers, and TypeScript UIs.

### 4.1 Canonical CAS Schema (`chronolog-abi/v1`)

Encoded as **canonical CBOR** (`@chronolog/canonical`, sorted integer keys) for CAS storage (`cas:sha256-<64-hex>`), with a bijective canonical JSON projection for developer tooling and `chronolog.lock.json`:

```typescript
export type FinalityTier =
  | 'provisional'
  | 'local-eventual'
  | 'tsa-soft'
  | 'bft-prefix'
  | 'hub-optimistic'
  | 'zk-final'

export type AbiTypeExpr =
  | { readonly kind: 'unit' | 'bool' | 'u64' | 'u128' | 'u256' | 'dec18' | 'bytes32' | 'address' }
  | { readonly kind: 'bytes'; readonly maxLen: number }
  | { readonly kind: 'option'; readonly inner: AbiTypeExpr }
  | { readonly kind: 'vec'; readonly elem: AbiTypeExpr; readonly maxLen: number }
  | { readonly kind: 'map'; readonly key: AbiTypeExpr; readonly val: AbiTypeExpr; readonly maxLen: number }
  | { readonly kind: 'named'; readonly name: string }
  | { readonly kind: 'bucket'; readonly assetId: string | null } // 64-hex or null (polymorphic)
  | { readonly kind: 'vaultRef' }
  | { readonly kind: 'cap'; readonly scope: string }

export interface AbiTypeDecl {
  readonly name: string
  readonly def:
    | { readonly kind: 'struct'; readonly fields: readonly { readonly name: string; readonly type: AbiTypeExpr }[] }
    | { readonly kind: 'enum'; readonly variants: readonly { readonly name: string; readonly fields: readonly AbiTypeExpr[] }[] }
}

export interface AbiAccessPattern {
  readonly slotIdx: number
  readonly topic: string
  /** Static key prefix (hex) plus optional payload field interpolation paths (e.g., ["$.vaultId"]). */
  readonly keyPrefixHex: string
  readonly dynamicKeyPaths: readonly string[]
  readonly mode: 'read' | 'write' | 'read-write'
}

export interface AbiCommandDecl {
  readonly name: string
  readonly payload: readonly { readonly name: string; readonly type: AbiTypeExpr }[]
  /** Linear handles transferred INTO the handler from the transaction's asset worktop. */
  readonly linearInputs: readonly { readonly name: string; readonly type: Extract<AbiTypeExpr, { kind: 'bucket' | 'vaultRef' | 'cap' }> }[]
  /** Linear handles returned OUT of the handler to the transaction's asset worktop / recipient vault. */
  readonly linearOutputs: readonly { readonly name: string; readonly type: Extract<AbiTypeExpr, { kind: 'bucket' }> }[]
  readonly access: readonly AbiAccessPattern[]
  readonly fuelCeiling: number
  /** Minimum finality tier the UI/client SHOULD display before treating submission as settled. */
  readonly recommendedFinality: FinalityTier
  /** Explicit deterministic rejection codes (subset of frozen + contract-local `app:*` codes). */
  readonly errors: readonly string[]
}

export interface AbiQueryDecl {
  readonly name: string
  readonly args: readonly { readonly name: string; readonly type: AbiTypeExpr }[]
  readonly returns: AbiTypeExpr
  readonly readAccess: readonly AbiAccessPattern[]
  /** If false (mandatory for balances/escrow/auth), UI hooks MUST refuse 'provisional' reads. */
  readonly supportsProvisional: boolean
}

export interface AbiEffectDecl {
  readonly slot: string
  readonly payload: AbiTypeExpr
  readonly minFinality: Exclude<FinalityTier, 'provisional' | 'local-eventual'>
}

export interface ChronologAbiV1 {
  readonly format: 'chronolog-abi/v1'
  readonly contractName: string
  readonly version: string
  readonly runtime: 'ctir-wasm2' | 'rust-wasm2' | 'quickjs'
  readonly partitionScope: 'public' | 'log' | { readonly kind: 'topics'; readonly topics: readonly string[] } | { readonly kind: 'group'; readonly group: string }
  readonly types: readonly AbiTypeDecl[]
  readonly commands: readonly AbiCommandDecl[]
  readonly queries: readonly AbiQueryDecl[]
  readonly effects: readonly AbiEffectDecl[]
  /** Required theorem names under `Chronolog.Verified.<contractName>.*` (empty for Tier-0 QuickJS). */
  readonly invariants: readonly string[]
}
```

**Canonical CBOR Field Key Map (`chronolog-abi/v1`):**
`0: format`, `1: contractName`, `2: version`, `3: runtime`, `4: partitionScope`, `5: types`, `6: commands` (sorted by `name`), `7: queries` (sorted by `name`), `8: effects` (sorted by `slot`), `9: invariants` (sorted lexicographically).

### 4.2 Deterministic Multi-Target Codegen (`chronolog-abi-gen`)

`chronolog-abi-gen` is a pure deterministic Tier-1 TypeScript tool (runnable in Node, browser, or `wasi-cas-v1` build derivations) taking one `chronolog-abi/v1` file and producing **four synchronized targets** with embedded `ABI_HASH` checks:

#### 1. TypeScript Frontend Hooks (`@chronolog-ledger/sdk-react` / vanilla TS)
* Generates strongly typed `U256` (`bigint` with range guards `0n ≤ x < 2n**256n`) and `Dec18` branded types (zero JS `number` floats for money!).
* Generates **finality-aware `createLiveView` hooks** consuming `UP-4`:
  ```typescript
  // Generated hook for query `escrowBalance` (supportsProvisional: false)
  export function useEscrowBalance(
    session: LogApplicationSession,
    args: { readonly escrowId: Bytes32 },
    opts?: { readonly minFinality?: FinalityTier } // defaults to 'bft-prefix'; rejects 'provisional'
  ): LiveQueryState<{ readonly balance: U256; readonly finality: FinalityTier }>
  ```
* Generates **command builders** that automatically:
  1. Validate payload schema with the exact same validator used inside the VM,
  2. Resolve concrete state keys from `access` (`keyPrefixHex` + `dynamicKeyPaths`) to attach the transaction's declared access list (preventing `ledger:access_list_violation`),
  3. Construct the linear asset manifest (`linearInputs` / `linearOutputs`) and enforce `fuelCeiling`,
  4. Return a typed finality tracker streaming transitions `'local-eventual' → 'tsa-soft' → 'bft-prefix' → 'hub-optimistic' → 'zk-final'`.

#### 2. QuickJS-NG Application Adapter Bindings
* Bridges the **Intra-Log Eventual ↔ Consensus Seam** ([00-ARCHITECTURE.md §2.1](00-ARCHITECTURE.md#21-intra-log-eventual--consensus-seam)) without violating `settlement:cross_partition_write`:
  * **Settled → Open (Deterministic Reads):** Generates read-only wrappers invoking `ctx.query(settledTopic, queryName, encodedArgs)` inside QuickJS collaborative reducers so open topics (e.g., project boards, invoices, agent workspaces) deterministically read authoritative balances and escrow states.
  * **Open → Settled (Structured Intents):** Generates typed intent-proposal constructors (`proposeEscrowReleaseIntent(...)`) that record unsigned/proposed intents in collaborative topics, which clients or authorized agents turn into properly signed commands targeting the settled partition (respecting Chronolog's rule that original signed intents are never automatically reauthored).
  * **Shared Schema Validator:** Emits zero-dependency ES module validators checked byte-identically inside both QuickJS-NG and the client SDK.

#### 3. `no_std` Rust Traits & Dispatchers (`chronolog-contract-rs`)
* Generates `pub trait <Contract>Handler` with exact typed signatures (including linear `Bucket`, `&VaultRef`, `&Cap` parameters).
* Generates the canonical CBOR encoder/decoder (zero-panic, bounded allocation) and `#[no_mangle] pub extern "C" fn chronolog_reduce(...)` / `chronolog_query(...)` entrypoints that unpack the ABI envelope, acquire linear handles from `chronolog:asset`, invoke the trait method, verify returned buckets, and pack the output envelope.
* Compiles identically for both `wasm32-unknown-unknown` and `riscv32im-unknown-none-elf`.

#### 4. Lean 4 `CTIR` Signatures & Obligation Stubs
* Generates `CTIR.TypeDecl` definitions, typed command/query constructor helpers, the exact `def contractHash : String := "<64-hex>"` constant, and `theorem` signature stubs under `namespace Chronolog.Verified.<contractName>` ready for proof completion and `lean4export`.

---

## 5. Security & Trust Boundaries (TCB Comparison)

### 5.1 Trusted Computing Base (TCB) Matrix

| Component | Lean 4 `CTIR` (`chronolog-ctir/v1`) | `no_std` Rust + `Charon`/`Aeneas` | QuickJS-NG + SQLite-CAS |
| :--- | :--- | :--- | :--- |
| **Proof Kernel** | `nanoda-lean4.wasm` (~5k LOC Rust `nanoda_lib`, fuel-metered WASI, zero `sorryAx`). | Same (`nanoda-lean4.wasm`). | Optional (`chronolog-prop-qjs` bounded testing or LemmaScript Stage A+B). |
| **Source → Proof Semantics Gap** | **Zero** (proofs run directly on `CTIR` AST; no external translator). | **Medium** (`Charon` MIR extraction + `Aeneas` Lean translation + Prelude fidelity). | **High** (LemmaScript checks hash linkage, not JS AST semantics). |
| **Compiler Codegen TCB** | **Tiny** (~1.5k–2.5k LOC pure Lean emitter; incrementally self-verified in Stages 2–3; zero floats by type). | **Large** (`rustc` + LLVM `wasm32`/`riscv32` backends; mitigated by reproducible builds + differential tests). | **Large** (QuickJS-NG bytecode compiler & interpreter). |
| **Runtime Sandbox TCB** | `WasmSandbox` (`chronolog-wasm/v2`, `forbidFloats: true`, `FuelMeter`) + Asset Kernel (Spec 02). | Same (`WasmSandbox` + Asset Kernel). | `QuickJsSandbox` + `FuelMeter` + SQLite-CAS VFS. |
| **Linear Asset Guarantee** | **3 layers:** Lean `LinM` + `CTIR.checkLinearity` + Runtime Asset Kernel (`ledger:unconsumed_bucket`). | **3 layers:** Rust affine types + `chronolog-lincheck` LLBC pass + Runtime Asset Kernel. | Runtime Asset Kernel only (via settled intents; cannot hold raw linear handles in open topics). |
| **Recommended Role** | **Constitutional core:** `$assets` extensions, `$staking`, `$gov`, bridges, primary vaults. | **High-stakes general contracts:** DEXs, orderbooks, auctions, complex protocols. | **Collaborative / eventual app layer:** notes, chats, UI state, agent workflows. |

### 5.2 Compiler Determinism & Reproducible Builds (`chronolog-drv/v2`)

Every deployed `chronolog-wasm/v2` contract backed by a `$seals.specs` entry MUST carry a `verifiable: true` `chronolog-drv/v2` build derivation (`binding.derivation`) whose `fn` matches `seal.buildEngineRef`:

1. **Lean `CTIR` Build Engine:** The `CTIR → chronolog-wasm/v2` emitter is itself compiled to a pinned WASI binary (`wasi-cas-v1`) with zero clock, zero RNG, and zero host filesystem paths. Any verifier node or browser can independently re-run `ctirRef → wasmManifestRef` inside `wasi-cas-v1` and verify bit-identical WASM output.
2. **Rust Build Engine:** Pinned container/deterministic builder (`chronolog-builder/v1` descriptor recording exact `rustc`, `lld`, `cargo`, `charon`, `aeneas`, `chronolog-lincheck` SHA-256 digests, `SOURCE_DATE_EPOCH=0`, `--remap-path-prefix`, sorted archive members). Any `$builders` challenger can independently rebuild `srcRef → wasmManifestRef` and challenge mismatches in `$builders`.
3. **Salted Private Contracts:** On private logs/groups, `srcRef`, `certRef`, and `contractRef` may be `salted:sha256-<hex>` commitments (`chronolog/drv-salt/v1`), preserving Chronolog's blind-host invariant (`counterexampleRef: null` in public CAS) while group members verify the opened derivations privately.

### 5.3 Attack Surface Analysis & Mitigations

| Attack Vector | Mechanism | Mitigation |
| :--- | :--- | :--- |
| **Semantic drift between proved model and deployed WASM** | Attacker proves theorem on Toy Model A, deploys malicious WASM B. | `nanoda-lean4.wasm` verifies `BIND_CONST Chronolog.Verified.<sym>.bodyHash` linking exact `srcRef` (`ctirRef` or Rust+LLBC) AND `wasmManifestRef`, plus `TopicKernel` checks `binding.derivation` (`buildEngineRef`) links `srcRef` to the deployed `moduleRef`. |
| **Axiom laundering / `sorry` smuggling / unsound Lean macro** | Proof uses `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axiom. | `nanoda-lean4.wasm` parses the raw kernel NDJSON export, hard-bans `sorryAx`/`*.sorryAx` (`sorry_axiom_forbidden`), and enforces strict whitelist `['Classical.choice', 'Quot.sound', 'propext']` (`disallowed_axiom:*`). `Lean.ofReduceBool` is **never** permitted. |
| **Verifier DoS via exponential Lean typechecking** | Malicious proof cert causes `nanoda-lean4.wasm` to hang or OOM. | `wasi-cas-v1` executes `nanoda-lean4.wasm` under `DEFAULT_NANODA_MAX_FUEL = 2_000_000_000` and `DEFAULT_NANODA_MAX_MEMORY_BYTES = 64 MiB`; exhaustion yields deterministic `'inconclusive'` (never `'proved'`), rejected by `$seals.specs`. |
| **Floating-point cross-CPU non-determinism** | NaN payload / subnormal divergence across x86, ARM, browser, `workerd`. | `CTIR` has no float type; Rust enforces `#![deny(clippy::float_arithmetic)]`; `WasmSandbox` (`UP-1`) rejects any module with `f32`/`f64` at load time (`wasm2:float_forbidden`). |
| **Dangling or duplicated linear `Bucket`** | Contract leaks funds or mints out of thin air via copy/drop. | Static `CTIR.checkLinearity` / `chronolog-lincheck` reject at build time; runtime Asset Kernel (Spec 02) tracks exact unforgeable handles and atomically aborts with `ledger:unconsumed_bucket` or `ledger:invalid_bucket_handle`. |
| **Cross-key undeclared state access / reentrancy** | Contract reads/mutates another account's slot or re-enters mid-transfer. | Static `accessListSound` theorem + runtime `UP-1` access-list check (`ledger:access_list_violation`) + Spec 02 call-frame lock (`ledger:reentrancy_blocked`). |
| **Compromised administrator weakens spec or swaps contract** | Admin removes `$seals.specs` entry or deploys unproved reducer. | `governance: 'sealed'` + `onRefuted: 'freeze'` + `seal_cannot_weaken`: monotonic ratchet binds even administrators; refutations freeze the topic (`verification_refuted`) until a valid proved upgrade passes pinned `verifierKeys` threshold or constitutional `$gov` quorum. |

---

## 6. Formal Verification Obligations & Acceptance Tests

### 6.1 Concrete Lean 4 `CTIR` Contract & Proof Blueprint

Below is the canonical reference structure (`Chronolog.Verified.escrow_v1`) that every constitutional `CTIR` contract follows, matching the `BIND_CONST` layout verified by `nanoda-lean4.wasm`:

```lean
import Chronolog.CTIR.Core
import Chronolog.CTIR.Linear
import Chronolog.CTIR.Semantics

namespace Chronolog.Verified.escrow_v1

-- Checked directly by nanoda-lean4.wasm via `BIND_CONST`
def contractHash : String :=
  "a1b2c3d4e5f60718293a4b5c6d7e8f90a1b2c3d4e5f60718293a4b5c6d7e8f90"
def bodyHash : String :=
  "0f1e2d3c4b5a69788796a5b4c3d2e1f00f1e2d3c4b5a69788796a5b4c3d2e1f0"

/-- Constitutional Escrow Release Handler in CTIR:
    Checks actor == arbiter, withdraws `amount` from escrow vault, deposits to payee vault. -/
def releaseHandler : CTIR.CHandler := {
  name        := "release"
  kind        := "command"
  params      := [ ("escrowVault", .linear .vaultRef)
                 , ("payeeVault",  .linear .vaultRef)
                 , ("arbiter",     .address)
                 , ("amount",      .u256) ]
  returns     := []
  access      := [ { slotIdx := 0, topic := "escrow", keyPrefix := "v/".toUTF8, mode := "read-write" } ]
  fuelCeiling := 50_000
  body :=
    .seq (.letIntr [4] .txActor [])
    (.seq (.require (.binOp .eq (.var 4) (.var 2)) "ledger:capability_denied")
    (.seq (.letIntr [5] .assetWithdraw [0, 3])     -- produces linear Bucket (var 5)
    (.seq (.letIntr []  .assetDeposit  [1, 5])     -- consumes linear Bucket (var 5)
          (.retOk []))))
}

def escrowModule : CTIR.CModule := {
  name     := "escrow_v1"
  abiHash  := contractHash
  types    := []
  helpers  := []
  handlers := [releaseHandler]
}

/-- 1. Static linearity succeeds and leaves zero dangling buckets on Ok exit. -/
theorem linearConsumption :
    CTIR.checkHandlerLinearity releaseHandler = .ok () := by
  decide

/-- 2. Static fuel & call-depth upper bounds are within declared ceiling. -/
theorem terminationAndFuelBound :
    let b := CTIR.staticBounds escrowModule releaseHandler.body
    CTIR.totalFuel b ≤ releaseHandler.fuelCeiling ∧
    b.maxCallDepth ≤ CTIR.WASM_MAX_CALL_DEPTH := by
  decide

/-- 3. Conservation of value across every accepted release transition. -/
theorem conservationOfValue
    (s s' : CTIR.ExecState) (tx : CTIR.TxEnv) (assetId : CTIR.Bytes32)
    (h : CTIR.evalHandler escrowModule releaseHandler s tx = .ok (s', [])) :
    CTIR.totalAssetSupply s' assetId = CTIR.totalAssetSupply s assetId := by
  -- Follows directly from assetWithdraw (vault -= amt, worktop += amt)
  -- followed by assetDeposit (worktop -= amt, payeeVault += amt).
  exact CTIR.Semantics.withdraw_then_deposit_conserves s s' tx assetId h

/-- 4. Only the designated arbiter can trigger an accepted release. -/
theorem authorizationSound
    (s s' : CTIR.ExecState) (tx : CTIR.TxEnv) (arbiter : CTIR.Address)
    (hArg : tx.argAddress 2 = some arbiter)
    (h : CTIR.evalHandler escrowModule releaseHandler s tx = .ok (s', [])) :
    tx.actor = arbiter := by
  exact CTIR.Semantics.require_eq_implies_actor s s' tx arbiter hArg h

/-- 5. Arithmetic and balance checks never silently wrap or trap. -/
theorem noOverflowOrTrap
    (s : CTIR.ExecState) (tx : CTIR.TxEnv) :
    CTIR.evalHandler escrowModule releaseHandler s tx ≠ .trap := by
  exact CTIR.Semantics.handler_total_no_trap escrowModule releaseHandler s tx

/-- 6. Every touched state key belongs to declared access slots. -/
theorem accessListSound :
    CTIR.checkAccessDeclarations escrowModule releaseHandler = .ok () := by
  decide

end Chronolog.Verified.escrow_v1
```

### 6.2 Cross-Backend Differential Equivalence Harness

Because `CTIR` and Rust+Aeneas both produce executable binaries (`chronolog-wasm/v2` and `riscv32im`) alongside Lean 4 functional models, the verification suite MUST run a **3-way differential property test** (`fast-check` + Lean evaluator) on every contract in CI:

1. **`CTIR` Differential Gate (`ctir-differential.property.test.ts`):**
   * Generates ≥10,000 randomized `(initialState, vaults, txEnv, payload)` inputs (including boundary values: `0`, `1`, `2^64-1`, `2^128-1`, `2^256-1`, overdrafts, wrong actor, max loop bounds).
   * Executes:
     1. Lean 4 `CTIR.evalHandler` reference interpreter (JSON/CBOR batch runner),
     2. Emitted `chronolog-wasm/v2` binary inside `WasmSandbox` (`forbidFloats: true`, real Spec 02 Asset Kernel & `FuelMeter`),
     3. Emitted `riscv32im` binary inside the deterministic RV32IM simulator (Spec 05).
   * **Assertions (must hold 100%):**
     * Exact byte-for-byte equality of `Outcome` (`ok` next-state root & vault balances vs exact `err` code).
     * Exact equality of emitted `ctx.effectId` receipts.
     * `wasmActualFuel ≤ staticFuelBound` and `wasmMaxCallDepth ≤ staticMaxCallDepth` on every single run (zero `vm:fuel_exhausted` or `vm:stack_exhausted`).
2. **Rust + Aeneas Differential Gate (`aeneas-differential.property.test.ts`):**
   * Compares Aeneas-extracted Lean 4 `Contract.reduce` against compiled `wasm32-unknown-unknown` (`WasmSandbox`) and `riscv32im-unknown-none-elf` across ≥5,000 randomized inputs, asserting identical state roots and rejection codes.
3. **Cross-Runtime Determinism Probe:**
   * Runs `nanoda-lean4.wasm` (dynamic in Node + precompiled `WebAssembly.Module` in Chromium/`workerd`) and `chronolog-wasm/v2` contracts across Node, Chromium, and `workerd`, asserting bit-identical `VerifyResultNode` and `stateRoot` outputs (extending `pnpm test:verify-determinism --require-browser`).

### 6.3 Negative & Mutation Acceptance Matrix

Following Chronolog's mutation-testing discipline ([`VERIFICATION.md`](file:///home/werg/chronolog/docs/VERIFICATION.md#implementation-and-proof-mutations)), every failure mode below MUST have a dedicated automated negative test and kill its corresponding deliberate mutant:

| Test ID | Target | Deliberate Fault / Attack | Expected Exact Error / Verdict |
| :--- | :--- | :--- | :--- |
| `NEG-01` | Lean `CTIR` | Introduce `partial def` or cyclic helper call `f → g → f` | Elaborator / `CTIR.checkAcyclic` compile-time rejection (no `chronolog-ctir/v1` emitted). |
| `NEG-02` | Lean `CTIR` | Omit `assetDeposit` on one `ifElse` branch (dangling `Bucket`) | `LinError.branchMismatch` / `LinError.unconsumedBucket` statically; if bypassed via raw WASM, runtime `ledger:unconsumed_bucket` + atomic rollback. |
| `NEG-03` | Lean `CTIR` | Pass same `Bucket` `VarId` twice to `assetMerge(b, b)` | `LinError.duplicateConsume` statically; if bypassed in raw WASM, runtime `ledger:invalid_bucket_handle`. |
| `NEG-04` | `WasmSandbox` (`UP-1`) | Inject single `f64.const 0` instruction into compiled `.wasm` | Load-time rejection: `wasm2:float_forbidden`. |
| `NEG-05` | Rust SDK | Use `f64` or `slice[i]` or `a + b` unchecked in contract crate | `rustc` / Clippy hard build failure (`clippy::float_arithmetic`, `clippy::indexing_slicing`, `clippy::arithmetic_side_effects`). |
| `NEG-06` | `chronolog-lincheck` | Wrap `Bucket` in `Option<Bucket>` and drop it on an `Ok` path | `chronolog-lincheck` LLBC hard failure (`ERR_LINEAR_DROP_ON_OK_PATH`). |
| `NEG-07` | `nanoda-lean4.wasm` | Prove `conservationOfValue` using `sorry` | `verdict: 'refuted'`, `reason: 'sorry_axiom_forbidden'`. |
| `NEG-08` | `nanoda-lean4.wasm` | Prove theorem using custom axiom or `Lean.ofReduceBool` | `verdict: 'refuted'`, `reason: 'disallowed_axiom:*'`. |
| `NEG-09` | `nanoda-lean4.wasm` | Omit one required obligation (`authorizationSound`) from export | `verdict: 'refuted'`, `reason: 'missing_required_theorem:Chronolog.Verified.*.authorizationSound'`. |
| `NEG-10` | `verifyLeanCertificate` | Mutate 1 byte of `CTIR` AST (`ctirRef`) or emitted `.wasm` without re-proving | `verdict: 'refuted'`, `reason: 'body_lean_mismatch'` or `'bound_const_mismatch:Chronolog.Verified.*.bodyHash'`. |
| `NEG-11` | `$seals.specs` / `TopicKernel` | Admin attempts to deploy tampered `chronolog-drv/v2` or weaken `governance: 'sealed'` | Rejected in-loop (`seal_cannot_weaken`, `seal:spec_claim_refuted`, or `verification_refuted` topic freeze). |
| `NEG-12` | `WasmSandbox` (`UP-1`) | Contract calls `stateSet` on a key outside its `chronolog-abi/v1` `access` pattern | Static `accessListSound` failure AND runtime `ledger:access_list_violation`. |
| `NEG-13` | `chronolog-abi-gen` | Drift in CBOR encoding between TS SDK, QuickJS adapter, Rust stub, and Lean `CTIR` | Cross-runtime golden CBOR roundtrip suite fails with exact field mismatch. |
| `NEG-14` | TypeScript UI Hook | Bind `supportsProvisional: false` balance query to `'provisional'` read view | Compile-time TS error + runtime guard refusing `'provisional'` finality for financial views. |

---

## 7. Implementation Package Layout

Work under this specification maps cleanly into isolated packages in `chronolog-ledger`:

| Package Path | Language | Responsibility |
| :--- | :--- | :--- |
| `packages/ctir-lean/` | Lean 4 | `CTIR` AST, `LinM` & `checkLinearity`, `staticBounds`, `CTIR.eval`, canonical CBOR (`chronolog-ctir/v1`), `CTIR → chronolog-wasm/v2` emitter, `CTIR → riscv32im` emitter, standard constitutional proofs. |
| `packages/contract-rs/` | Rust (`no_std`) | `chronolog-contract-rs` SDK (`Bucket`, `VaultRef`, `Cap`, `U256`, `Dec18`, bounded CBOR, dual `wasm32`/`riscv32im` HAL) + `chronolog-lincheck` Charon LLBC linearity checker. |
| `packages/aeneas-prelude/` | Lean 4 | `Chronolog.Aeneas.Prelude` functional specification of Asset Kernel & `math256` intrinsics for `Charon`+`Aeneas` proofs. |
| `packages/abi/` | TypeScript | `chronolog-abi/v1` canonical CBOR codec, validator, `contractHash` calculator, and `chronolog-abi-gen` (TS UI hooks, QuickJS adapters, Rust stubs, Lean `CTIR` stubs). |
| `packages/verify-contracts/` | TypeScript | `chronolog-ctir/v1` and Rust+Aeneas `chronolog-proof-cert/v1` builders, `nanoda-lean4.wasm` integration tests, 3-way differential harness, and `NEG-01`–`NEG-14` mutation suite. |
