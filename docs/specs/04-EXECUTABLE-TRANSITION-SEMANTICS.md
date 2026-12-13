# 04 — Executable Transition Semantics (`CRL`)

**Status:** Active Foundational Specification (Working Draft — Phase 0 Reference Semantics)  
**Central Question:** *What is the smallest total, formally verifiable machine capable of expressing useful economic applications portably?*  
**Depends On:** [00-CHRONOLOG-REFACTORS.md](00-CHRONOLOG-REFACTORS.md) (`CR-1`, `CR-2`, `CR-3`, `CR-4`, `CR-5`, `CR-6`, `CR-8`), `01-COMPUTATION-AND-EVIDENCE.md`, `02-TEMPORAL-SEMANTICS.md`, `03-RESOURCES-AND-AUTHORITY.md`  
**Upstream References:** [`docs/VERIFICATION.md`](file:///home/werg/chronolog/docs/VERIFICATION.md), [`specs/lean/LedgerProofV1.lean`](file:///home/werg/chronolog/specs/lean/LedgerProofV1.lean), [`packages/verify/src/lean.ts`](file:///home/werg/chronolog/packages/verify/src/lean.ts), [`packages/kernel/src/fuel.ts`](file:///home/werg/chronolog/packages/kernel/src/fuel.ts), [`packages/materializer/src/wasm-instrumentation.ts`](file:///home/werg/chronolog/packages/materializer/src/wasm-instrumentation.ts)

> **Working-draft stability note:** Per [00-CHRONOLOG-REFACTORS.md §4](00-CHRONOLOG-REFACTORS.md#4-shared-naming-conventions-for-specs-0106), no wire format tag or opcode numbering in this document is declared *frozen* until backed by the Phase 0 executable Lean 4 reference evaluator, TypeScript reference evaluator, `crl-interpreter.wasm`, and shared conformance vectors.

---

## 1. Design Philosophy — One Directly Interpreted Small Formal Core (`CRL`)

Earlier exploratory drafts proposed a dual-toolchain stack (a Lean-to-WASM compiler, a Lean-to-RISC-V compiler, a `no_std` Rust contract SDK with a custom linearity checker, a Rust-to-Lean extraction pipeline, and dynamic WASM contract loading). As established in the architectural review ([2026-12-13-gpt-astra-6.3-review.md §§11–15](../reviews/2026-12-13-gpt-astra-6.3-review.md)), that design compounds compiler-correspondence obligations, breaks Cloudflare Workers portability, and enlarges the trusted computing base (TCB) by orders of magnitude.

`chronolog-ledger` instead adopts **one tiny, directly executable, syntactically total contract language — `CRL` (Chronolog Resource Language)** — specified as an inductive AST and total evaluator in **Lean 4**, stored as canonical data in Chronolog CAS, and executed by **one fixed, float-free, precompiled WASM interpreter (`crl-interpreter.wasm`)**.

```text
                       Lean 4 (`CRL.Semantics`)
              ┌───────────────────┴───────────────────┐
              │                                       │
   Machine-checked contract proofs         Canonical `CRL` AST data
   (checked by `nanoda-lean4.wasm`)        (`chronolog-crl-ast/v1` in CAS)
              │                                       │
              └───────────────────┬───────────────────┘
                                  ▼
                One fixed `crl-interpreter.wasm`
            (float-free `no_std` Rust, statically bundled)
                                  │
                                  ▼
            Independent Resource Conservation Checker (Spec 03)
                                  │
                                  ▼
               Authenticated Domain State (`@chronolog/prolly`)
```

### 1.1 Three Hard Problems Solved at Once

1. **Tiny TCB & Zero Per-Contract Semantic Gap:**  
   `CRL` synthesizes four proven ideas: **Simplicity's** structurally bounded core, **Move's** explicit resource discipline, **eUTXO's** stateless transaction-level predicate validation, and **Lean 4's** executable dependent-type semantics. Because a `CRL` contract is *canonical AST data* rather than compiled machine code, Lean 4 proofs reason directly over `CRL.evalProgram program ctx` — the exact AST executed at runtime. There is no per-contract JS-to-Lean, Rust-to-Lean, or Lean-to-WASM compiler in the TCB; semantic correspondence need only be established *once* for the single tiny interpreter (`crl-interpreter.wasm` ⇔ `CRL.evalProgram`).
2. **True Node / Browser / Cloudflare `workerd` Portability (`CR-6`):**  
   Standard Cloudflare Workers prohibit dynamic `WebAssembly.Module` compilation of arbitrary bytes fetched from CAS ([workerd-plugin.ts](file:///home/werg/chronolog/packages/peer-session/src/workerd-plugin.ts#L42-L50)). By statically bundling **`crl-interpreter.wasm`** once in Chronolog's fixed interpreter registry — following the exact pattern already proven in production for `authority-jet.wasm` and `sqlite-cas.wasm` — any replica on Node.js, a browser, or Cloudflare `workerd` executes newly deployed `CRL` contracts from CAS with **zero dynamic WASM compilation**.
3. **Clean Future Path to Transparent Post-Quantum Proving (Phase 5):**  
   Compiling contracts to both WASM and RISC-V introduces a hard cross-ISA semantic correspondence problem. By contrast, proving one small, float-free, ~25-constructor `CRL` transition evaluator inside a transparent PQ proof system (e.g., Plonky3 / WHIR behind `CR-8`'s `ProofBackend` interface) is dramatically smaller, cleaner, and preserves a single canonical transition relation across normal execution, light verification, and future validity proofs.

### 1.2 Explicit Separation of Correctness Claims & TCB

Totality is only one property among many. Each assurance claim in `CRL` has an explicit mechanism and boundary:

| Property | Established By | Scope / Honest Boundary |
| :--- | :--- | :--- |
| **Termination** | Syntactic totality of `CRL` AST + Lean 4 structural induction proof on `evalExpr` | Unconditional for all well-typed `CRL` programs; does not depend on fuel. |
| **Bounded execution** | Static AST bound `staticCost(prog)` + runtime `SovereignFuelMeter` (`UsageVector`) | `staticCost` bounds abstract `CRL` steps; `SovereignFuelMeter` enforces exact operational WASM/hash/byte ceilings (§2.4). |
| **Determinism** | Pure first-order semantics, zero floats, canonical CBOR, pre-loaded inputs | Bit-identical `Outcome` across Node, Chromium, Firefox, WebKit, and `workerd`. |
| **Memory safety** | Static bounded types (`Bytes(N)`, `Vec(T, maxLen)`) + fixed-cap arena in `crl-interpreter.wasm` | No heap escapes; linear memory hard-capped at instrumentation time. |
| **Linearity & Conservation** | Independent **Resource Conservation Checker** (Spec 03) | Enforced outside `CRL`; even a trivially-`accept` predicate cannot mint or destroy resources. |
| **Authorization & Functional Correctness** | Contract-specific Lean 4 theorems checked by `nanoda-lean4.wasm` | Proved against `CRL.evalProgram` for the pinned `programRef`. |
| **Interpreter Correspondence** | 3-way differential testing (Lean 4 vs TS ref vs `crl-interpreter.wasm`), formal audit, and future Low\*/Aeneas verification of `crl-interpreter` | Not yet machine-proved at Phase 0; minimized by keeping `crl-interpreter` ~1,200 LOC of float-free `no_std` Rust. |
| **Protocol & Settlement Correctness** | Chronolog `DomainFoldEngine`, `DomainSettlementTracker`, TLA+ models, and `ClaimEvidence` (`CR-4`, `CR-5`) | Separate from single-transition predicate validity. |

---

## 2. Exact Grammar, Type System & Static Bounds of `CRL`

A `CRL` program is a **stateless, pure validation predicate** attached to a `VersionedObject` (or to an issuance/minting policy). When a signed `TransitionIntent` proposes consuming a set of objects and creating successor objects, each involved object's `CRL` predicate inspects the immutable `TransitionContext` and returns either `accept` or `reject(code)`.

### 2.1 Type System (`Ty`)

Every value in `CRL` has a statically known, finite, bounded representation:

| Type | Representation & Static Bound | Notes |
| :--- | :--- | :--- |
| `Bool` | `false \| true` (1 byte) | Logical truth value. |
| `U64` | Unsigned 64-bit integer (`0 .. 2^64 - 1`) | Used for timestamps (`effectiveTimeMs`), heights (`authorityHeight`), versions, indices, lengths. |
| `U128` | Unsigned 128-bit integer (`0 .. 2^128 - 1`) | Primary fungible resource quantity type. |
| `U256` | Unsigned 256-bit integer (`0 .. 2^256 - 1`) | High-precision ratios, intermediate `mulDivFloor`, large supply caps. |
| `Bytes32` | Fixed 32-byte array | Canonical `principalId`, `ObjectId`, `ResourceId`, `logId`, `txId`, `programRef` digest, `agreementDigest`. |
| `Bytes(maxLen)` | Byte string of length `0 .. maxLen` (`1 ≤ maxLen ≤ 4096`) | Bounded arbitrary metadata / labels / commitments. |
| `Option(T)` | `None \| Some(v : T)` | Used for checked arithmetic, safe indexing, optional fields (e.g., optional `arbiter`). |
| `Record(fields)` | Ordered list `[(name, Ty)]`, canonical UTF-8 sorted field names (`1 .. 32` fields) | Nominal-free structural product; serialized in canonical field order. |
| `Variant(cases)` | Ordered list `[(tag, Ty)]`, canonical UTF-8 sorted tags (`1 .. 32` cases) | Closed tagged sum; `match` must be statically exhaustive. |
| `Vec(T, maxLen)` | Sequence of `0 .. maxLen` values of type `T` (`1 ≤ maxLen ≤ 256`) | Statically bounded length; enables total `fold` without loops. |

**Canonical integer encoding rule:** Every integer type (`U64`, `U128`, `U256`) uses **unsigned big-endian fixed-width bytes** when hashed or encoded into canonical `Bytes` (`8`, `16`, or `32` bytes respectively), and CBOR unsigned integers (`0..2^64-1`) or fixed-width big-endian byte strings (`U128`/`U256`) on the wire. This establishes one canonical numeric representation across `CRL`, `@chronolog/prolly`, and future Phase 5 circuits (resolving the endianness inconsistency identified in Review §10).

**Explicitly excluded types:** `f32`/`f64` floats, signed arbitrary-precision `BigInt`, unbounded `String`/`Bytes`/`Vec`, pointers/references, function values (first-order only), recursive types, mutable references, and hash maps.

### 2.2 Expressions (`Expr`) & Read-Only Context Primitives

`CRL` expressions are pure, first-order, and statically typed:

```text
Expr ::=
  -- Literals & Bindings
  | LitBool(b) | LitU64(n) | LitU128(n) | LitU256(n) | LitBytes32(b32) | LitBytes(bs, maxLen)
  | Var(deBruijnIdx : Nat)
  | Let(e1, body)                                     -- binds Var(0) in body

  -- Control Flow (all total & exhaustive)
  | If(cond, thenE, elseE)
  | MatchOption(scrutinee, noneE, someBody)           -- binds payload at Var(0)
  | MatchVariant(scrutinee, branches : List Expr)     -- 1 branch per Variant tag in canonical order

  -- Constructors & Projections
  | NoneOf(ty) | SomeOf(e)
  | MkRecord(fields : List Expr) | GetField(recE, fieldIdx)
  | MkVariant(tagIdx, payloadE, variantTy)
  | EmptyVec(elemTy, maxLen)
  | VecLen(vecE)                                      -- -> U64
  | VecGet(vecE, idxE : U64)                          -- -> Option(T)

  -- Bounded Iteration (ONLY looping construct in CRL)
  | Fold(vecE : Vec(T, maxLen), initE : Acc, stepBody)
      -- stepBody evaluates with Var(0) = elem : T, Var(1) = acc : Acc
      -- statically bounded by at most `maxLen` iterations!

  -- Equality, Ordering & Logic
  | Eq(a, b)                                          -- defined on all non-Vec or bounded Eq types
  | Lt(a, b) | Le(a, b)                               -- defined on U64, U128, U256
  | Not(a) | And(a, b) | Or(a, b)                     -- short-circuiting pure boolean ops

  -- Checked Arithmetic (never traps; returns Option(IntTy))
  | AddChecked(a, b)                                  -- U64/U128/U256 -> Option(same)
  | SubChecked(a, b)                                  -- returns None on underflow
  | MulChecked(a, b)                                  -- returns None on overflow
  | DivFloor(a, b)                                    -- returns None if b == 0
  | MulDivFloor(a, b, denom)                          -- exact widening (a * b) / denom -> Option(same)
  | WidenU64ToU128(e) | WidenU128ToU256(e)            -- lossless conversions

  -- Cryptography & Canonical Hashing
  | Sha256(bytesE : Bytes(N))                         -- -> Bytes32
  | EncodeCanonical(e)                                -- deterministic CBOR bytes bounded by staticMaxBytes(ty)

  -- Read-Only TransitionContext Inspection
  | CtxSelfObject                                     -- -> ObjectView
  | CtxInputs                                         -- -> Vec(ObjectView, MAX_TX_INPUTS)
  | CtxRefInputs                                      -- -> Vec(ObjectView, MAX_TX_REFS)
  | CtxOutputs                                        -- -> Vec(OutputSpec, MAX_TX_OUTPUTS)
  | CtxSigners                                        -- -> Vec(Bytes32, MAX_TX_SIGNERS)
  | CtxHasCap(principalE : Bytes32, capTagE : Bytes(64)) -- -> Bool (at authorityHeight)
  | CtxEffectiveTimeMs                                -- -> U64
  | CtxAuthorityHeight                                -- -> U64
  | CtxLogId                                          -- -> Bytes32
  | CtxDomainIdHash                                   -- -> Bytes32
  | CtxTxId                                           -- -> Bytes32
  | CtxRedeemer                                       -- -> RedeemerTy (declared per program)
  | CtxCertifiedExports                               -- -> Vec(ExportView, MAX_TX_EXPORTS)
  | CtxDeclaredEffects                                -- -> Vec(EffectView, MAX_TX_EFFECTS)

  -- Terminal Outcome (predicate body has type OutcomeTy)
  | Accept
  | Reject(code : U32)
```

#### Built-in Context Record Views

All context views are concrete, statically bounded `CRL` `Record` types populated by the host before entering `crl-interpreter.wasm`:

* `ResourceEntry = Record { resourceId: Bytes32, amount: U128 }` (fungible balance; non-fungible resources carry `amount = 1` and unique `resourceId` per Spec 03).
* `ObjectView = Record { objectId: Bytes32, version: U64, mode: Variant { Owned(Bytes32), Shared, Immutable }, predicateHash: Bytes32, resources: Vec(ResourceEntry, 16), datumHash: Bytes32, datumBytes: Bytes(1024) }`.
* `OutputSpec = Record { mode: Variant { Owned(Bytes32), Shared, Immutable }, predicateHash: Bytes32, resources: Vec(ResourceEntry, 16), datumHash: Bytes32, datumBytes: Bytes(1024) }`.
* `ExportView = Record { sourceLogId: Bytes32, sourceDomainHash: Bytes32, claimDigest: Bytes32, certifiedHeight: U64 }`.
* `EffectView = Record { slot: Bytes(64), kind: Bytes(64), payloadHash: Bytes32 }`.

Each `CRL` `Program` declares its expected `datumTy`, `redeemerTy`, and `body : Expr` (typed to return `OutcomeTy`). Before evaluating `body`, the interpreter deterministically decodes `selfObject.datumBytes` as `datumTy` and the transaction's per-input redeemer bytes as `redeemerTy` (returning deterministic `reject(ERR_BAD_DATUM)` / `reject(ERR_BAD_REDEEMER)` on schema mismatch) and binds them as `Var(1)` (`datum`) and `Var(0)` (`redeemer`). Helper `DecodeDatum(ty, bytesE) -> Option(ty)` lets a predicate inspect proposed output datums safely without dynamic reflection.

#### Protocol-Level Static Caps (Phase 0 Defaults)

| Parameter | Phase 0 Default | Rationale |
| :--- | ---: | :--- |
| `MAX_TX_INPUTS` | 32 | Bounds `CtxInputs` iteration & witness size. |
| `MAX_TX_REFS` | 32 | Bounds read-only reference objects. |
| `MAX_TX_OUTPUTS` | 32 | Bounds `CtxOutputs` iteration & conservation check. |
| `MAX_TX_SIGNERS` | 16 | Bounds ML-DSA-65 signature verifications per `TransitionIntent`. |
| `MAX_TX_EXPORTS` | 8 | Bounds admitted `CertifiedExport` claims per intent. |
| `MAX_TX_EFFECTS` | 8 | Bounds declared `DomainEffect` emissions per intent. |
| `MAX_AST_NODES` | 4,096 | Bounds contract AST size & `nanoda-lean4.wasm` proof size. |
| `MAX_AST_DEPTH` | 64 | Guarantees tiny call-stack footprint inside `crl-interpreter.wasm`. |
| `MAX_FOLD_NESTING` | 3 | Prevents super-polynomial static cost blowup. |

### 2.3 Explicitly Excluded from `CRL` v1

To keep the formal semantics small, parallelizable, and free of reentrancy hazards (Review §§11, 14), `CRL` v1 **forbids**:

1. **Synchronous mutable subcalls:** Contracts never invoke other contracts mid-execution. Multi-party atomic workflows (payment + escrow + fee + receipt) compose at the **`TransitionIntent` level**, where every involved predicate validates the same complete proposed transition.
2. **Mutable callbacks & read-only reentrancy:** No contract observes partially mutated intermediate state.
3. **Dynamic code loading / higher-order closures:** All code is a static, closed `CRL` AST pinned by `programRef` in CAS.
4. **Ambient state reads:** A predicate can only inspect the explicitly declared `inputs`, `refInputs`, `outputs`, `certifiedExports`, and pre-materialized `authorityHeight` capability table. It cannot query arbitrary keys in `@chronolog/prolly` or sibling domains (`CR-2`).
5. **Unbounded recursion or `while` loops:** Every iteration is a `Fold` over a `Vec(T, maxLen)` with a compile-time constant upper bound.

### 2.4 Static Cost vs. Operational Fuel Correspondence

We explicitly distinguish three layers of resource bounding (addressing Review §12 directly):

1. **Layer A — Syntactic Termination (Mathematical Theorem):**  
   Because `CRL` has no recursion, no `while`, and `Fold` recurses strictly over a finite `List` bounded by `maxLen`, Lean 4 proves `evalProgram` terminates for every well-typed `Program` and `TransitionContext` without needing a fuel countdown for soundness.
2. **Layer B — Static Worst-Case AST Cost (`staticCost : Program → StaticBounds`):**  
   A pure structural function over the typed AST computes `(maxAbstractSteps, maxStackSlots, maxScratchBytes)` deterministically at deploy time:
   * `steps(Lit | Var | Ctx*) = 1`
   * `steps(If c t e) = 1 + steps(c) + max(steps(t), steps(e))`
   * `steps(MatchVariant s bs) = 1 + steps(s) + max_{b ∈ bs} steps(b)`
   * `steps(Fold v init body) = 1 + steps(v) + steps(init) + maxLen(v) * (2 + steps(body))`
   * `steps(Sha256 b) = 1 + steps(b) + ceil(maxLen(b) / 64) * 16`  
   A domain's activation policy rejects any `CRL` program whose `staticCost` exceeds the domain's configured ceiling (e.g., `maxAbstractSteps ≤ 65_536`, `maxScratchBytes ≤ 512 KiB`), preventing pathological nested-fold contracts from ever being bound.
3. **Layer C — Runtime Operational Metering (`SovereignFuelMeter` / `UsageVector`):**  
   `staticCost` proves an upper bound in the *abstract `CRL` step model*; **it does not by itself prove exact WASM instruction counts, CBOR decoding overhead, or host hashing cost**. Runtime enforcement therefore remains strictly under Chronolog's deterministic `SovereignFuelMeter` ([packages/kernel/src/fuel.ts](file:///home/werg/chronolog/packages/kernel/src/fuel.ts)):
   * Every `crl-interpreter.wasm` execution charges `UsageVector` (`wasmOps`, `bytesHashed`, `casBytes`, `pageReads`, `pageWrites`, `sigVerifies`) against the domain's `CostSchedule` (`chronolog-cost-schedule/v1`, `perFactMaxFuel` / `perStatementMaxFuel`).
   * The interpreter's injected `__chronolog_fuel` global traps deterministically with `vm:fuel_exhausted` if an adversarial input or overly tight caller budget exceeds the operational limit.
   * For any program passing `staticCost ≤ ceiling`, calibration tests verify `worstCaseOperationalFuel(prog) ≪ perFactMaxFuel`, so honest well-typed contracts never suffer unexpected fuel exhaustion under normal domain schedules.

---

## 3. Executable Semantics in Lean 4 & Fixed Interpreter (`crl-interpreter.wasm`)

### 3.1 Canonical Lean 4 Semantics (`CRL.Semantics`)

The authoritative specification of `CRL` is a small, zero-axiom, executable Lean 4 module (`specs/lean/CrlSemantics.lean`). Every construct has an exact big-step evaluation rule:

```lean
namespace CRL

abbrev Bytes32 := { bs : ByteArray // bs.size = 32 }

inductive Ty where
  | bool | u64 | u128 | u256 | bytes32
  | bytes (maxLen : Nat)
  | option (inner : Ty)
  | record (fields : List (String × Ty))
  | variant (cases : List (String × Ty))
  | vec (elem : Ty) (maxLen : Nat)
  deriving Repr, DecidableEq

inductive Val where
  | vBool (b : Bool)
  | vU64 (n : UInt64)
  | vU128 (n : Nat)          -- invariant: n < 2^128
  | vU256 (n : Nat)          -- invariant: n < 2^256
  | vBytes32 (b : ByteArray) -- invariant: b.size = 32
  | vBytes (b : ByteArray)
  | vNone
  | vSome (v : Val)
  | vRecord (fields : List Val)
  | vVariant (tagIdx : Nat) (payload : Val)
  | vVec (elems : List Val)
  deriving Repr

inductive Outcome where
  | accept
  | reject (code : UInt32)
  deriving Repr, DecidableEq

inductive EvalResult where
  | ok (v : Val)
  | done (o : Outcome)
  | typeErr            -- unreachable for well-typed programs (proved by `eval_sound`)
  | outOfSteps         -- unreachable when `steps ≥ staticCost prog`
  deriving Repr

structure TransitionContext where
  logId            : ByteArray      -- 32 B
  domainIdHash     : ByteArray      -- 32 B
  txId             : ByteArray      -- 32 B
  authorityHeight  : UInt64
  effectiveTimeMs  : UInt64
  selfObject       : Val            -- ObjectView
  inputs           : List Val       -- ≤ MAX_TX_INPUTS
  refInputs        : List Val       -- ≤ MAX_TX_REFS
  outputs          : List Val       -- ≤ MAX_TX_OUTPUTS
  signers          : List ByteArray -- ≤ MAX_TX_SIGNERS (principalIds)
  caps             : List (ByteArray × ByteArray) -- (principalId, capTag) snapshot at authorityHeight
  certifiedExports : List Val       -- ≤ MAX_TX_EXPORTS
  declaredEffects  : List Val       -- ≤ MAX_TX_EFFECTS

structure Program where
  version    : Nat        -- 1
  datumTy    : Ty
  redeemerTy : Ty
  body       : Expr       -- must type-check to `OutcomeTy` with env `[redeemerTy, datumTy]`

/-- Total structural big-step evaluator (no `partial`, no `unsafe`). -/
def evalExpr (ctx : TransitionContext) (env : List Val) : Expr → Nat → EvalResult
  | _, 0 => .outOfSteps
  | .accept, _ + 1 => .done .accept
  | .reject code, _ + 1 => .done (.reject code)
  | .var idx, _ + 1 =>
      match env[idx]? with
      | some v => .ok v
      | none   => .typeErr
  | .letBind e1 body, fuel + 1 =>
      match evalExpr ctx env e1 fuel with
      | .ok v1 => evalExpr ctx (v1 :: env) body fuel
      | other  => other
  | .fold vecE initE stepBody, fuel + 1 =>
      match evalExpr ctx env vecE fuel, evalExpr ctx env initE fuel with
      | .ok (.vVec xs), .ok initVal =>
          xs.foldlM (fun acc x =>
            match evalExpr ctx (x :: acc :: env) stepBody fuel with
            | .ok nextAcc => Except.ok nextAcc
            | other       => Except.error other
          ) initVal
          |> fun r => match r with | .ok v => .ok v | .error e => e
      | _, _ => .typeErr
  | ... -- remaining pure constructors

/-- Top-level total predicate semantics. -/
def evalProgram (prog : Program) (ctx : TransitionContext)
    (datumVal redeemerVal : Val) : Outcome :=
  let budget := staticCost prog
  match evalExpr ctx [redeemerVal, datumVal] prog.body budget with
  | .done o => o
  | _       => .reject ERR_INTERNAL_SEMANTIC_GUARD
```

Two core metatheorems are proved once in `specs/lean/CrlMeta.lean` and exported via `nanoda-lean4.wasm`:

1. **`type_safety_no_typeErr`:** For any `prog` with `checkProgram prog = .ok bounds` and well-typed `(ctx, datumVal, redeemerVal)`, `evalExpr` never returns `.typeErr`.
2. **`static_cost_sufficient`:** For any well-typed `prog`, running `evalExpr` with `budget = staticCost prog` never returns `.outOfSteps`; it always terminates in `.done .accept` or `.done (.reject code)`.

### 3.2 Canonical CAS Encoding (`chronolog-crl-ast/v1`)

A `CRL` program is stored as a canonical deterministic CBOR CAS node (`format: 'chronolog-crl-ast/v1'`). Consistent with [`packages/records/src/cas.ts`](file:///home/werg/chronolog/packages/records/src/cas.ts#L226-L228), **`programRef` is the canonical Chronolog CAS node digest** (`cas:sha256-<hex>` over the canonical CAS node envelope including links and domain separation—never an unframed raw blob digest, resolving Review §10).

Before any `CRL` program is admitted to a domain registry or executed:
1. Canonical CBOR decoding enforces exact tag ordering, no trailing bytes, no duplicate map keys, and `bytes.length ≤ 65_536`.
2. `checkProgram(prog)` verifies every static cap (§2.2), exhaustive `MatchVariant` arms, `maxLen` bounds, and well-typedness of `body : OutcomeTy`.

### 3.3 Fixed Interpreter Architecture (`crl-interpreter.wasm`)

`crl-interpreter.wasm` is a small (~1,200 LOC) **`no_std` Rust** crate (`crates/crl-interpreter`) compiled to `wasm32-unknown-unknown` with a pinned Rust toolchain (`rust-toolchain.toml`) and reproducible build flags (`-C opt-level=s -C target-feature=-simd128 -C panic=abort`).

* **Float-free enforcement (`CR-6`):** Built with zero floating-point types or soft-float routines, and verified at build and load time via `instrumentWasmModule(bytes, { forbidFloats: true, maxMemoryBytes: 4 * 1024 * 1024 })` (`wasm-strict`). Any float opcode (`f32.*`, `f64.*`) causes `WasmModuleRejectedError('float_forbidden')`.
* **Statically bundled & hash-pinned (`CR-6`):** Shipped inside `@chronolog/ledger-core` and registered in Chronolog's bundled interpreter registry by its exact SHA-256 (`CRL_INTERPRETER_WASM_SHA256`). On Cloudflare Workers, `workerd-plugin.ts` imports the precompiled `WebAssembly.Module` statically—identical to `authority-jet.wasm` and `sqlite-cas.wasm`.
* **Minimal, pure host ABI:**
  * **Imports:** ONLY `chronolog.sha256(in_ptr: i32, in_len: i32, out_ptr: i32) -> i32` (which also charges `bytesHashed` on `SovereignFuelMeter`). **Zero `cas_get`, zero `cas_put`, zero WASI, zero clock/RNG.**
  * **Exports:** `memory` (max 64 pages = 4 MiB), `crl_alloc(len: i32) -> i32`, `crl_eval(prog_ptr, prog_len, ctx_ptr, ctx_len, out_ptr, out_cap) -> i32`, plus the instrumented metering globals `__chronolog_fuel`, `__chronolog_depth`, and `__chronolog_grow_refused`.
* **Deterministic Arena & Stack Limits:** Uses a single reset-per-call bump arena inside linear memory (no general `dlmalloc`/`wee_alloc` fragmentation). Call depth is capped both statically (`MAX_AST_DEPTH = 64` + iterative worklist / bounded recursion) and dynamically by `__chronolog_depth ≤ WASM_MAX_CALL_DEPTH (1024)`.
* **Strict Fault vs. Rejection Boundary (`PageLogFold.tla`):**
  * **Before calling `crl_eval`:** The host resolves every declared CAS node (`programRef`, consumed/referenced object datums, `CertifiedExport` proofs) from the domain's scoped CAS. If any declared CAS node is missing or storage fails, the fold throws **`FoldInterruptedError`** / **`HostFaultError`** and halts at the decided prefix—never synthesizing a deterministic rejection!
  * **During `crl_eval`:** If the host refuses `memory.grow` below the module's declared maximum (`__chronolog_grow_refused = 1`) or the WASM engine encounters an unexpected host crash, the runner throws **`HostFaultError`** (retryable infrastructure fault).
  * **Deterministic outcomes:** `Outcome.accept`, `Outcome.reject(code)`, and `SovereignFuelExhaustedError` (`vm:fuel_exhausted` when `__chronolog_fuel < 0`) are pure deterministic outcomes recorded in `CommandOutcomeRecord` identically on every replica.

### 3.4 Pairing `CRL` with the Independent Resource Conservation Checker (Spec 03)

`CRL` predicates never mutate ledger state directly. Instead, a resource domain executes every `TransitionIntent` through a strict five-stage atomic pipeline inside `DomainFoldEngine`:

```text
Signed TransitionIntent
  │
  ▼  1. Pre-load & Auth Verification (Host / DomainFoldEngine)
        • Verify ML-DSA-65 signatures -> `signers: Vec<principalId>` (CR-3)
        • Load `authority` capability snapshot at `authorityHeight` (CR-2)
        • Load all declared `inputs`, `refInputs`, `programRef`s from CAS
        • Missing declared CAS / storage error ==> FoldInterruptedError (never reject!)
  │
  ▼  2. Ownership, Version & Exclusivity Check (Spec 03)
        • Every consumed `ObjectId` exists in live `@chronolog/prolly` state at exact `version`
        • No duplicate `ObjectId` in `inputs`
        • Owned objects without custom predicate require owner ∈ `signers`
  │
  ▼  3. Independent Resource Conservation Checker (Spec 03)
        • For every ResourceId `r`:
            Σ_{in ∈ inputs} qty(in, r) + authorizedMint(r)
              == Σ_{out ∈ outputs} qty(out, r) + authorizedBurn(r)
        • Non-fungible linear identities preserved 1-to-1
        • Checked with exact U256 arithmetic, INDEPENDENTLY of any CRL predicate!
  │
  ▼  4. Pure `CRL` Predicate Evaluation (`crl-interpreter.wasm`)
        • For every consumed input (and any issuance/burn policy predicate):
            outcome_i = crl_eval(prog_i, immutableTransitionContext)
        • Order-independent & parallelizable across inputs (zero shared mutable state)
        • Every predicate must return `Outcome.accept`
  │
  ▼  5. Atomic Commit or Full Rollback
        • Iff Steps 2, 3, AND all Step 4 predicates succeed:
            retire consumed ObjectIds, insert successor VersionedObjects into `@chronolog/prolly`,
            emit declared `DomainEffect`s (`effectId`), advance `ExecutionFrontier`.
        • Otherwise: zero state mutation; record deterministic `CommandOutcomeRecord` (`rejected` or `fuel_exhausted`) + `UsageVector`.
```

Because Step 3 runs independently of Step 4, **conservation is a kernel invariant, not a per-contract trust assumption**. Even an unverified or trivially-`accept` `CRL` predicate can never mint money, duplicate a non-fungible asset, or double-spend a retired `ObjectId`.

---

## 4. Generalized On-Log Proof-Carrying Deployment (`nanoda-lean4.wasm`, `CR-6`)

### 4.1 Closing Stage A's Semantic Gap

In Chronolog's existing Layer 4 verifier ([packages/verify/src/lean.ts](file:///home/werg/chronolog/packages/verify/src/lean.ts#L362-L400)), `chronolog-proof-cert/v1` links a JavaScript source file (`srcRef`) to a Lean 4 export via Stage A (`extractLemmaScriptArtifacts`), which hashes the JS contract comments (`contractHash`) and normalized JS text (`bodyHash`). As [`docs/VERIFICATION.md` §4](file:///home/werg/chronolog/docs/VERIFICATION.md#L79) honestly notes, Stage A does not prove semantic equivalence between the JavaScript body and the Lean model.

`CRL` eliminates that per-contract semantic gap via `CR-6`:

1. The author defines the `CRL` contract AST directly in Lean 4 (`def program : CRL.Program := ...`) and proves the domain's required theorems directly over `CRL.evalProgram program`.
2. In the Lean module `Chronolog.Verified.<contractName>`, the proof binds `semanticsHash` (pinning the exact `CrlSemantics.lean` export hash) and exports the closed AST definition `Chronolog.Verified.<contractName>.program : CRL.Program` alongside its required theorems (following the `Chronolog.Verified.<name>.*` convention in [`specs/lean/LedgerProofV1.lean`](file:///home/werg/chronolog/specs/lean/LedgerProofV1.lean)).
3. **Zero compiler-axiom binding check:** Because `native_decide` introduces `Lean.ofReduceBool`, **`CRL` proof certificates forbid `sorryAx`, `Lean.ofReduceBool`, and `Lean.trustCompiler`** (permitting only `[]` for constructive proofs, or at most standard Lean core axioms `['propext', 'Quot.sound', 'Classical.choice']`). Instead, `verifyLeanCertificate()` performs two deterministic steps:
   * **Kernel check:** Runs `nanoda-lean4.wasm` on `cert.leanExportRef` to verify `semanticsHash`, the type of `Chronolog.Verified.<name>.program : CRL.Program`, every required theorem in `cert.theorems`, and the allowed-axiom list.
   * **AST-to-CAS hash check:** Reads the closed constructor term of `Chronolog.Verified.<name>.program` directly from the verified `lean4export` stream, serializes it with the canonical `chronolog-crl-ast/v1` CBOR encoder, and verifies `casHash(encoded) === cert.programRef`.
4. Thus, **the exact AST that `nanoda-lean4.wasm` type-checked theorems over is bit-for-bit identical to the `programRef` executed by `crl-interpreter.wasm`**, with zero per-contract JS/Rust-to-Lean semantic gap.

### 4.2 Generalized `chronolog-proof-cert/v1` Binding (`CR-6`)

Extending [`packages/records/src/verification-objects.ts`](file:///home/werg/chronolog/packages/records/src/verification-objects.ts#L85-L95) cleanly without breaking legacy JS Stage-A certificates:

```ts
export interface CrlProofCertNode {
  readonly format: 'chronolog-proof-cert/v1'
  readonly targetKind: 'crl-ast'                // distinguishes from legacy 'js-stage-a'
  readonly semanticsRef: string                 // cas:sha256-... of pinned CRL.Semantics Lean export
  readonly programRef: string                   // cas:sha256-... of canonical chronolog-crl-ast/v1 AST
  readonly contractName: string                 // namespace Chronolog.Verified.<contractName>
  readonly leanExportRef: string                // cas:sha256-... of lean4export 3.1.0 artifact
  readonly axioms: readonly string[]            // forbidden: sorryAx, Lean.ofReduceBool, Lean.trustCompiler
  readonly theorems: readonly string[]          // exact theorem names verified by nanoda-lean4.wasm
}
```

### 4.3 Three Clean Verification Governance Modes (Fixing `requires_builders_and_seals_sealed`)

In legacy Chronolog ([packages/protocol/src/seals-schema.ts](file:///home/werg/chronolog/packages/protocol/src/seals-schema.ts#L240-L245)), setting `governance: 'sealed'` on `$seals.specs` hard-requires sealing legacy `$builders` and `$seals` reducers (`requires_builders_and_seals_sealed`), coupling direct proof verification to challengeable builder governance (Review §13).

On the unified `DomainFoldEngine` (`CR-1`, `CR-6`), a domain's **binding admission policy** cleanly separates three orthogonal verification modes:

| Mode | Policy Name | Who Checks `nanoda-lean4.wasm`? | Trust & Recovery Model | Best Fit |
| :--- | :--- | :--- | :--- | :--- |
| **Mode 1** | `direct-nanoda` | **Every replica deterministically** inside the domain binding-activation fold (using statically bundled `nanoda-lean4.wasm` + `SovereignFuelMeter`). | **Zero committee trust, zero challenge window, zero `$builders` dependency.** An activation fact lacking a valid proof cert or failing any required theorem is deterministically rejected on every replica (`crl:proof_invalid`). | Constitutional `CRL` predicates (transfers, escrows, issuance rules) whose exports verify in milliseconds. |
| **Mode 2** | `committee-attested` | Pinned verification committee (`verifierKeys`, `threshold` ML-DSA-65 signatures) attests `(programRef, certRef, engineRef)` via `chronolog-attestation/v1`; any replica may also re-verify locally. | **Committee liveness + deterministic verifiability.** Avoids running heavy Lean exports on constrained edge/mobile replicas on the critical path; recovery follows explicit committee rotation rules in the `authority` domain. | Larger multi-module proofs or mobile-first consumer domains. |
| **Mode 3** | `challengeable-derivation` | Optimistic verifier publishes `chronolog-drv/v2` + `chronolog-verify-result/v1`; challengers may dispute within a bounded window via the domain's challenge handler. | **Optimistic dispute model.** Requires an immutable/sealed challenge handler (`requires_challenge_handler_sealed` applies *strictly* to Mode 3, never leaking into Mode 1!). | Heavy property suites, TLA+ models, or legacy QuickJS reducers. |

A domain may monotonically ratchet from Mode 3 → Mode 2 → Mode 1, or start directly in Mode 1 (`direct-nanoda`) at genesis with zero `$builders` machinery.

### 4.4 Standard Proof Obligations for `CRL` Economic Contracts

A resource domain using `direct-nanoda` or `committee-attested` binds a required obligation list per contract class. For an escrow / conditional-transfer predicate, the standard obligations in `Chronolog.Verified.<name>.*` are:

1. **`wellTyped`:** `CRL.checkProgram program = .ok bounds` with `bounds.maxSteps ≤ DOMAIN_MAX_STEPS` (guarantees syntactic termination, bounded scratch memory, and no `.typeErr`).
2. **`totalBounded`:** `∀ ctx d r, ∃ o, CRL.evalProgram program ctx d r = o` (trivial corollary of `wellTyped` + `CRL.Meta.static_cost_sufficient`, explicitly instantiated for the deployed `program`).
3. **`authPrecondition`:** Every `Outcome.accept` requires a valid authorizing signer in `ctx.signers` (or verified capability via `ctx.hasCap` at `authorityHeight`) matching the contract's stated authority rule.
4. **`outputRoutingAndBinding`:** Every `Outcome.accept` requires successor output(s) carrying at least the escrowed `(assetId, amount)` to the designated recipient (`seller` on release, `buyer` on refund) and preserves the immutable `agreementDigest`.
5. **`noUnintendedDrain`:** No transition without the required authorization + timing condition can return `Outcome.accept` (paired with Spec 03's kernel-level `conservation_invariant`, guaranteeing end-to-end value safety).

---

## 5. Coexistence with QuickJS-NG & Future Rust/Aeneas Path

### 5.1 Two Complementary Execution Tiers Inside One Chronolog Runtime

`CRL` does **not** replace QuickJS-NG, SQLite-CAS, or `@chronolog/datalog`. Chronolog's strength is letting applications choose the minimum agreement and assurance each domain actually needs (`CR-2`):

```text
┌────────────────────────────────────────────────┐      ┌──────────────────────────────────────────────────┐
│ Collaborative / Eventual Domain (`workspace`)  │      │ Settled Resource Domain (`escrow-ledger`)        │
│ • Ordering: `authored-crdt` (offline-first)    │      │ • Ordering: `settled-sequence` / `causal-object` │
│ • Runtime: QuickJS-NG + SQLite-CAS + Datalog   │      │ • Runtime: `crl-interpreter.wasm` + Conservation │
│ • UI: `createLiveView` + TypeScript SDK        │      │ • State: `@chronolog/prolly` (`VersionedObject`) │
│ • Commitment: `domainStateRoot('workspace')`   │      │ • Commitment: `domainStateRoot('escrow-ledger')` │
└───────────────────────┬────────────────────────┘      └────────────────────────┬─────────────────────────┘
                        │                                                        │
   1. Offline edits converge; agreed document                  2. Client submits signed `TransitionIntent`
      pinned by exact `agreementDigest: Bytes32` ───────────────▶ funding escrow bound to `agreementDigest`
                                                                                 │
   3. Later edits to `workspace` mutate ONLY                   4. Escrow settles under BFT committee;
      `domainStateRoot('workspace')` — escrow                     emits `ClaimEvidence` + durable `DomainEffect`
      datum & `domainStateRoot('escrow-ledger')`  ◀────────────── (observed via `AcceptancePolicy` in UI)
      remain bit-for-bit untouched!
```

Cross-domain interaction obeys `CR-2` strictly:
* **Zero shared mutable state:** A `CRL` predicate never reads a QuickJS domain's tables directly; it reads immutable digests (`agreementDigest`) or explicitly admitted `CertifiedExport` records carried inside the signed `TransitionIntent`.
* **Uniform `ClaimEvidence` & `AcceptancePolicy` (`CR-5`):** A TypeScript UI running `createLiveView` renders both the collaborative document (under `POLICY_DRAFT_LOCAL`) and the escrow settlement state (under `POLICY_BFT_PREFIX` / `POLICY_SETTLED_EFFECT`), surfacing the exact `agreementDigest` covered by the escrow even after newer collaborative drafts exist.

### 5.2 Future Secondary Frontend: `no_std` Rust + `Charon`/`Aeneas` (Post-Phase 1)

`CRL` v1 intentionally avoids building a Rust contract compiler on day one. Once Phases 0–3 validate the resource model and `CRL` ergonomics on real workloads, a secondary Rust developer experience can be introduced cleanly along two strictly gated options without enlarging `CRL` v1's TCB:

1. **Option A (Preferred — Rust-to-`CRL` Frontend):** A restricted pure `no_std` Rust DSL (`#[crl_predicate]`) compiles directly to canonical `chronolog-crl-ast/v1` AST bytes (with optional `Charon` → `Aeneas` export to prove equivalence against a high-level Lean spec). **Preserves zero dynamic WASM compilation and uses the exact same `crl-interpreter.wasm` and `nanoda-lean4.wasm` path.**
2. **Option B (Optional High-Expressiveness Extension — `wasm-strict` + `Charon`/`Aeneas`):** For domains that explicitly opt out of `workerd` dynamic-WASM portability or pre-bundle domain WASM modules, a verified `no_std` Rust module compiled under `wasm-strict` (`forbidFloats: true`) may run behind the same independent Spec 03 Resource Conservation Checker, subject to an explicit `translatorRef` / compiler-correspondence admission policy (never silently conflated with `CRL` direct-AST proofs).

---

## 6. Worked Example: The Sharpest Minimal Core Escrow Predicate & Verification Suite

This example implements the defining demonstration from [2026-12-13-gpt-astra-6.3-review.md §23](../reviews/2026-12-13-gpt-astra-6.3-review.md#23-the-sharpest-minimal-core): two participants collaboratively draft a purchase agreement offline, commit the agreed version by its exact `agreementDigest`, fund an escrow bound to that digest, continue editing the workspace without altering the escrow, and settle via authorized release (or timeout refund) producing a verified `DomainEffect`.

### 6.1 Funding vs. Spending Lifecycle

* **Funding (`TransitionIntent` #1 — Create Escrow):** The buyer signs a `TransitionIntent` consuming their owned fungible coin object(s) (validated by the standard owner-signature `CRL` predicate) and proposing two outputs: (1) a shared `VersionedObject` holding `(assetId, amount)`, pinned to `escrowProgramRef`, with immutable `EscrowDatum { buyer, seller, arbiter, assetId, amount, agreementDigest, deadlineMs }`, and (2) any change coin returned to `buyer`. Spec 03's Conservation Checker verifies `in_coin == escrow_amount + change` independently.
* **Settlement (`TransitionIntent` #2 — Release or Refund):** Consumes the escrow `VersionedObject` with an `EscrowRedeemer` (`Release` or `Refund`) and proposes output(s) paying `seller` (on `Release`) or `buyer` (on `Refund`) plus an optional declared `DomainEffect` (`kind: "escrow.settled"`, `payloadHash = sha256(agreementDigest || outcomeTag)`).

### 6.2 Concrete `CRL` Predicate (`escrow_v1`)

Written in readable `CRL` surface syntax (which desugars 1-to-1 to canonical `CRL.Expr` constructors and `chronolog-crl-ast/v1` CBOR):

```text
-- Static Type Declarations
type EscrowDatum = Record {
  agreementDigest : Bytes32,
  amount          : U128,
  arbiter         : Option(Bytes32),
  assetId         : Bytes32,
  buyer           : Bytes32,
  deadlineMs      : U64,
  seller          : Bytes32,
}

type EscrowRedeemer = Variant {
  Refund  : Record { _unit : Bool },
  Release : Record { receiptDigest : Bytes32 },
}

-- Helper: true iff `principal` is in `ctx.signers()`
fn isSignedBy(signers: Vec(Bytes32, 16), p: Bytes32) -> Bool =
  fold(signers, false, |acc, s| acc || (s == p))

-- Helper: sum of `assetId` paid to `Owned(recipient)` across `outputs`
-- (saturating/checked: returns None on U128 overflow -> deterministic reject)
fn paidTo(outputs: Vec(OutputSpec, 32), recipient: Bytes32, assetId: Bytes32) -> Option(U128) =
  fold(outputs, Some(0u128), |accOpt, out|
    match accOpt {
      None => None,
      Some(total) =>
        match out.mode {
          Owned(owner) =>
            if owner == recipient then
              fold(out.resources, Some(total), |rAcc, r|
                match rAcc {
                  None => None,
                  Some(sub) =>
                    if r.resourceId == assetId then addChecked(sub, r.amount)
                    else Some(sub)
                })
            else Some(total),
          Shared    => Some(total),
          Immutable => Some(total),
        }
    })

-- Predicate Entrypoint (inlines helpers into pure first-order CRL.Expr; max fold nesting = 2)
predicate escrow_v1(datum: EscrowDatum, redeemer: EscrowRedeemer) -> Outcome {
  let signers = ctx.signers();
  let outputs = ctx.outputs();

  match redeemer {
    Release(rel) =>
      -- 1. Receipt must bind the exact immutable agreementDigest from funding
      if rel.receiptDigest != datum.agreementDigest then
        reject(1001u32) -- ERR_AGREEMENT_DIGEST_MISMATCH
      else
        -- 2. Authorized by buyer OR (designated arbiter with active `arbiter` cap at authorityHeight)
        let buyerOk = isSignedBy(signers, datum.buyer);
        let arbiterOk = match datum.arbiter {
          None      => false,
          Some(arb) => isSignedBy(signers, arb) && ctx.hasCap(arb, b"scope:arbiter"),
        };
        if !(buyerOk || arbiterOk) then
          reject(1002u32) -- ERR_RELEASE_UNAUTHORIZED
        else
          -- 3. Seller must receive at least `datum.amount` of `datum.assetId`
          match paidTo(outputs, datum.seller, datum.assetId) {
            None       => reject(1003u32), -- ERR_AMOUNT_OVERFLOW
            Some(paid) =>
              if paid >= datum.amount then accept
              else reject(1004u32)         -- ERR_SELLER_UNDERPAID
          },

    Refund(_) =>
      -- 1. Authorized by seller early cancel, OR buyer at/after `deadlineMs`
      let sellerCancel = isSignedBy(signers, datum.seller);
      let buyerTimeout = isSignedBy(signers, datum.buyer)
                         && (ctx.effectiveTimeMs() >= datum.deadlineMs);
      if !(sellerCancel || buyerTimeout) then
        reject(1005u32) -- ERR_REFUND_UNAUTHORIZED_OR_EARLY
      else
        -- 2. Buyer must receive at least `datum.amount` of `datum.assetId`
        match paidTo(outputs, datum.buyer, datum.assetId) {
          None       => reject(1003u32), -- ERR_AMOUNT_OVERFLOW
          Some(paid) =>
            if paid >= datum.amount then accept
            else reject(1006u32)         -- ERR_BUYER_UNDERPAID
        },
  }
}
```

**Static cost profile of `escrow_v1`:**
* Max fold nesting: `2` (`outputs` ≤ 32 × `resources` ≤ 16 = ≤ 512 inner steps).
* `staticCost(escrow_v1)`: `< 4,500` abstract steps, `< 24` stack depth, `< 32 KiB` scratch arena — well under any domain ceiling and fast enough for millisecond execution and small Phase 5 circuits.

### 6.3 Machine-Checked Lean 4 Theorem Statements (`specs/lean/EscrowV1.lean`)

Following the exact namespace convention checked by `nanoda-lean4.wasm` ([`LedgerProofV1.lean`](file:///home/werg/chronolog/specs/lean/LedgerProofV1.lean)):

```lean
import CrlSemantics
import CrlMeta

namespace Chronolog.Verified.escrow_v1

def semanticsHash : String := CRL.SEMANTICS_EXPORT_SHA256
def program : CRL.Program := /* exact canonical AST of escrow_v1 above */

/-- 1. Static well-typedness and boundedness (implies total termination). -/
theorem wellTyped :
    ∃ bounds, CRL.checkProgram program = .ok bounds ∧ bounds.maxSteps ≤ 8192 := by
  ...

/-- 2. Release requires exact agreementDigest AND (buyer signature OR capable arbiter),
       and guarantees `seller` receives at least `datum.amount` of `datum.assetId`. -/
theorem release_safe (ctx : CRL.TransitionContext) (d : EscrowDatum) (receipt : Bytes32)
    (h : CRL.evalProgram program ctx (encodeDatum d) (encodeRelease receipt) = .accept) :
    receipt = d.agreementDigest
    ∧ (d.buyer ∈ ctx.signers ∨ (∃ arb, d.arbiter = some arb ∧ arb ∈ ctx.signers ∧ (arb, "scope:arbiter") ∈ ctx.caps))
    ∧ sumPaidTo ctx.outputs d.seller d.assetId ≥ d.amount := by
  ...

/-- 3. Refund requires either seller consent OR (buyer signature ∧ effectiveTimeMs ≥ deadlineMs),
       and guarantees `buyer` receives at least `datum.amount` of `datum.assetId`. -/
theorem refund_safe (ctx : CRL.TransitionContext) (d : EscrowDatum)
    (h : CRL.evalProgram program ctx (encodeDatum d) encodeRefund = .accept) :
    (d.seller ∈ ctx.signers ∨ (d.buyer ∈ ctx.signers ∧ ctx.effectiveTimeMs.toNat ≥ d.deadlineMs.toNat))
    ∧ sumPaidTo ctx.outputs d.buyer d.assetId ≥ d.amount := by
  ...

/-- 4. Non-interference: mutating any unrelated read-only ref or workspace state
       (leaving `ctx.signers`, `ctx.outputs`, `ctx.caps`, `ctx.effectiveTimeMs` unchanged)
       cannot alter `escrow_v1`'s outcome. -/
theorem workspace_edit_noninterference
    (ctx₁ ctx₂ : CRL.TransitionContext) (d r : CRL.Val)
    (hEq : ctx₁.signers = ctx₂.signers ∧ ctx₁.outputs = ctx₂.outputs
         ∧ ctx₁.caps = ctx₂.caps ∧ ctx₁.effectiveTimeMs = ctx₂.effectiveTimeMs) :
    CRL.evalProgram program ctx₁ d r = CRL.evalProgram program ctx₂ d r := by
  ...

end Chronolog.Verified.escrow_v1
```

When paired with Spec 03's kernel-level `conservation_invariant`, `release_safe` + `refund_safe` establish that an active escrow can *only* settle by delivering its full escrowed value to `seller` (under the exact bound `agreementDigest` and authorized release) or back to `buyer` (under seller cancellation or post-deadline timeout)—and never leaks funds regardless of how `TransitionIntent` is constructed.

### 6.4 3-Way Differential Conformance & Verification Tests

Phase 0 and Phase 1 gate every change to `CRL` semantics, `crl-interpreter.wasm`, or `escrow_v1` with a strict multi-runtime verification suite (extending Chronolog's Layer 3 & Layer 4 harnesses in [`docs/VERIFICATION.md`](file:///home/werg/chronolog/docs/VERIFICATION.md)):

| Suite | Implementations Compared | What Must Pass |
| :--- | :--- | :--- |
| **3-Way Semantic Parity** | 1. Lean 4 `CRL.evalProgram` (`lake exe crl-oracle`)<br>2. Pure TS reference (`@chronolog/crl-ref`)<br>3. `crl-interpreter.wasm` on **Node 24**, **Chromium**, and **Cloudflare `workerd`** | Bit-identical `Outcome` (`accept` / exact `reject(code)`) across all golden vectors + 10,000+ `fast-check` generated well-typed `CRL` programs and `TransitionContext`s. |
| **Boundary & Adversarial Corpus** | All 3 evaluators + `checkProgram` | `U64`/`U128`/`U256` overflow/underflow/div-by-zero (`None`), `MulDivFloor` near `2^256-1`, `Vec` at exact `maxLen` and `maxLen + 1` rejection, malformed/non-canonical CBOR rejection, `MAX_AST_DEPTH` / `MAX_FOLD_NESTING` bounds. |
| **Float-Free & Fuel Determinism** | `instrumentWasmModule(..., { forbidFloats: true })` + `SovereignFuelMeter` on Node, Chromium, `workerd` | Exact `CRL_INTERPRETER_WASM_SHA256` match; deliberate float-opcode WASM mutant rejected with `WASM_MODULE_REJECTED:float_forbidden`; identical `UsageVector` and `vm:fuel_exhausted` cutoffs across all three runtimes. |
| **Fault vs. Rejection Isolation** | `DomainFoldEngine` + injected storage / CAS / `memory.grow` faults | Missing `programRef` or datum CAS node yields `FoldInterruptedError` (never `Outcome.reject`); `__chronolog_grow_refused = 1` yields `HostFaultError`; replica catches up cleanly after fault heals to identical `domainStateRoot`. |
| **On-Log `nanoda-lean4.wasm` Proof Gate** | `verifyLeanCertificate()` in Node, Chromium, and precompiled `workerd` | Accepts genuine `escrow_v1.export` in Mode 1 (`direct-nanoda`); rejects mutated AST (`programHash` mismatch), missing theorem, forbidden axiom (`sorryAx` / `Lean.ofReduceBool`), and weakened domain seal. |
| **Escrow Proof & Implementation Mutations** | Lean 4 mutation suite + Vitest mutation suite | Deleting `rel.receiptDigest != datum.agreementDigest`, dropping `ctx.effectiveTimeMs() >= datum.deadlineMs`, weakening `paid >= datum.amount`, or bypassing Conservation Checker must each be **killed** by both the named Lean theorem and the runtime test. |
