# 04 — Executable Transition Semantics (`CRL`)

**Status:** Active Foundational Specification (Working Draft — Pass 2, addressing all P0/P1/P2 findings from [2026-12-13-gpt-astra-6.3-review-pass2.md](../reviews/2026-12-13-gpt-astra-6.3-review-pass2.md); no wire tags or opcode numbers are frozen prior to Phase 0 Lean 4 + TypeScript golden conformance vectors)  
**Central Question:** *What is the smallest structurally total, formally verifiable machine capable of expressing economic transition predicates portably across Lean 4, TypeScript, and a single statically bundled WASM interpreter?*  
**Sole Canonical Owner Of (per [Spec 00 §2.1](00-CHRONOLOG-REFACTORS.md)):** `CRL` AST (`Ty` including `OutcomeTy`, complete `Expr`), typing rules, aggregate type-expansion and scratch bounds, structurally total Lean 4 `evalExpr` / `evalProgram`, exact cumulative cost semantics (`stepCostExpr`, `staticMaxSteps`, `staticMaxScratchBytes`), `crl-interpreter.wasm` ABI and float-free instrumentation profile, extended `nanoda-lean4.wasm` proposition/AST verifier, `chronolog-proof-cert/v2`, and `escrow_v1`.  
**Imports Normatively From:**
* [00-CHRONOLOG-REFACTORS.md](00-CHRONOLOG-REFACTORS.md) — Normative Hash Preimage Registry (§2.2), Strict Ledger CBOR Profile (§2.3), `CR-6` / `CR-8`.
* [03-RESOURCES-AND-AUTHORITY.md](03-RESOURCES-AND-AUTHORITY.md) — `U256`, `OwnershipGuard`, `VersionedObject`, `ProposedIdentity`, `ProposedObject`, `TransitionIntent`, `EscrowDatum`, `EscrowRedeemer`, the payout effect (§1.3), the Universal Conservation Checker, and the six-stage transition kernel (§2.2).
* [06-COMPOSITION-AND-MINIMAL-CORE.md](06-COMPOSITION-AND-MINIMAL-CORE.md) — Authoritative Phase 0–7 roadmap (§4) and the 11 golden conformance vectors (§5).  
**Upstream References:** [`docs/VERIFICATION.md`](file:///home/werg/chronolog/docs/VERIFICATION.md), [`specs/lean/LedgerProofV1.lean`](file:///home/werg/chronolog/specs/lean/LedgerProofV1.lean), [`specs/lean/wasi-checker/src/main.rs`](file:///home/werg/chronolog/specs/lean/wasi-checker/src/main.rs), [`packages/records/src/verification-objects.ts`](file:///home/werg/chronolog/packages/records/src/verification-objects.ts), [`packages/verify/src/lean.ts`](file:///home/werg/chronolog/packages/verify/src/lean.ts), [`packages/kernel/src/fuel.ts`](file:///home/werg/chronolog/packages/kernel/src/fuel.ts), [`packages/materializer/src/wasm-instrumentation.ts`](file:///home/werg/chronolog/packages/materializer/src/wasm-instrumentation.ts), [`packages/peer-session/src/workerd-plugin.ts`](file:///home/werg/chronolog/packages/peer-session/src/workerd-plugin.ts)

> **Working-Draft & Roadmap Alignment Policy (`§5`):** Per [Spec 00 §2](00-CHRONOLOG-REFACTORS.md) and [Spec 06 §4](06-COMPOSITION-AND-MINIMAL-CORE.md), **Phase 0** requires the executable Lean 4 reference evaluator (`formal/lean/ChronologLedger/`), the independent TypeScript reference evaluator (`@chronolog-ledger/crl-ref`), Strict Ledger CBOR codecs, and bit-identical agreement on all **11 golden conformance vectors**. No wire tag or opcode numbering freezes before those vectors pass. The float-free `crl-interpreter.wasm` (`crates/crl-interpreter`, pinned by `CRL_INTERPRETER_SHA256`) already exists and is tested against both (§6.4). Upstream strict `forbidFloats` instrumentation, static `workerd` build-manifest pinning, and the extended `nanoda-lean4.wasm` proposition/AST checker are **Phase 3 (`CR-6`)** designs with no code.

---

## 1. Design Philosophy — One Directly Interpreted Small Formal Core (`CRL`)

Earlier exploratory drafts proposed a dual-toolchain stack (Lean-to-WASM and Lean-to-RISC-V compilers, a `no_std` Rust contract SDK with a custom linearity checker, a Rust-to-Lean extraction pipeline, and dynamic WASM contract loading). That design compounds compiler-correspondence obligations, breaks Cloudflare Workers portability, and enlarges the trusted computing base (TCB) by orders of magnitude.

`chronolog-ledger` instead adopts **one tiny, directly executable, structurally total contract language — `CRL` (Chronolog Resource Language)** — specified as a complete inductive AST and structurally total evaluator in **Lean 4**, stored as canonical data in Chronolog CAS (`chronolog-crl-ast/v1`), and evaluated by three implementations that must agree: the Lean 4 model, the TypeScript reference evaluator, and **one fixed, float-free WASM interpreter (`crl-interpreter.wasm`)**. A ledger binding's signed config chooses which of the last two runs predicates on replicas (`predicates: 'reference' | 'wasm'`, §5.1).

```text
                       Lean 4 (`ChronologLedger.CrlEval`)
              ┌────────────────────────┴────────────────────────┐
              │                                                 │
   Machine-checked contract proofs                   Canonical `CRL` AST data
   (Phase 3 design: extended `nanoda-lean4.wasm`     (`chronolog-crl-ast/v1`; `programRef`
    via `chronolog-proof-cert/v2`)                    is its CAS leaf hash)
              │                                                 │
              └────────────────────────┬────────────────────────┘
                                       ▼
          Predicate engine named by the binding config: the TS reference
          evaluator (`reference`) or `crl-interpreter.wasm` (`wasm`, float-free
          `no_std` Rust, pinned by SHA-256, called through `chronolog:wasm`)
                                       │
                                       ▼
          Six-stage transition kernel & Universal Conservation
                       Checker (Spec 03 §2.2–§2.3)
                                       │
                                       ▼
              Ledger topic state on the page log (Spec 03 §1.3)
```

### 1.1 Three Hard Problems Solved at Once

1. **Tiny TCB & Zero Per-Contract Compiler Gap:**  
   Because a `CRL` contract is *canonical AST data* rather than compiled machine code, Lean 4 theorems reason directly over `CRL.evalProgram program ctx` — the exact AST executed at runtime. There is no per-contract JS-to-Lean, Rust-to-Lean, or Lean-to-WASM compiler in the TCB; interpreter correspondence need only be established once for `crl-interpreter.wasm ⇔ CRL.evalProgram`.
2. **One Pinned Interpreter, No Per-Contract WASM (`CR-6`):**  
   A new `CRL` contract is data, so deploying it never compiles WASM. The only WASM module is `crl-interpreter.wasm`, which a ledger replica holds in its CAS (`LedgerContent.interpreter`, `packages/runtime/src/ledger-session.ts`) and the binding config names (`crl: 'cas:sha256-…'`). Standard Cloudflare Workers prohibit dynamic `WebAssembly.Module` compilation from bytes fetched from CAS ([`workerd-plugin.ts`](file:///home/werg/chronolog/packages/peer-session/src/workerd-plugin.ts#L42-L68)); statically bundling the one interpreter behind a build manifest (§3.3) is the Phase 3 design for `workerd`.
3. **Clean Future Path to Transparent Post-Quantum Proving (Phase 5):**  
   Proving one small, float-free, directly interpreted `CRL` transition evaluator behind `CR-8`'s `ProofBackend` interface avoids cross-ISA compiler equivalence between WASM and RISC-V while keeping a single canonical transition relation across execution, stateless verification, and future validity proofs.

### 1.2 Explicit Separation of Correctness Claims & TCB

Each assurance claim in `CRL` has an explicit mechanism, phase, and honest boundary:

| Property | Established By | Phase | Scope / Honest Boundary |
| :--- | :--- | :--- | :--- |
| **Termination** | Lean 4 `evalExpr` runs a plan compiled from the checked program by recursion on its depth, with folds over finite `Vec`s (no evaluation fuel parameter) | Phase 0 | Unconditional for all well-typed `CRL` programs. |
| **Abstract Step & Scratch Bounds** | Exact cumulative cost semantics `stepCostExpr` + static upper bounds `staticMaxSteps` / `staticMaxScratchBytes` | Phase 0 | `stepCostExpr ≤ staticMaxSteps` is proved in Lean 4 (`step_cost_sound`); independent of WASM instruction counts. |
| **Operational Resource Metering** | Chronolog's per-fact fuel: the page-log fold meters each fact against a fixed 1,000,000 fuel (`fuelBudget`, at `a20f857a`), and its cost schedule charges each WASM instruction one fuel (§5.1) | Now | Bounds the reducer and any `chronolog:wasm` call. It is why page-log bindings run `predicates: 'reference'` (§5.1). |
| **Determinism** | Pure first-order semantics, zero floats, Strict Ledger CBOR (Spec 00 §2.3), frozen materialized inputs | Phase 0 / 3 | Bit-identical outcome and statement fuel across Lean 4, the TS reference and `crl-interpreter.wasm`, tested on Node (§6.4); Chromium and `workerd` are not tested. |
| **Linearity, Conservation & Payout Allocation** | Independent Stage 4 Universal Conservation Checker + Stage 5 escrow shape and payout checks (Spec 03 §2.2–§2.4) | Phase 0–1 | Enforced outside `CRL`; even a trivially-`accept` predicate cannot mint, destroy, or double-satisfy resources. |
| **Authorization & Functional Correctness** | Contract-specific Lean 4 theorems; checking them on-log against **policy-supplied propositions** by extended `nanoda-lean4.wasm` is the Phase 3 design (§4) | Phase 1 / 3 | Today the escrow theorems are proved over the Lean ledger `transition` (§6.3); no on-log proof check exists. |
| **Interpreter Correspondence (`FM-7`)** | 3-way differential testing (Lean 4 vs TS ref vs `crl-interpreter.wasm`, §6.4), formal audit, and future Low\*/Aeneas verification | Phase 3 | Not machine-proved; minimized by keeping `crl-interpreter` small (1,391 lines of float-free `no_std` Rust). |
| **Protocol & Finality Correctness** | Chronolog's fold and anchor finality (`decideDomain`), TLA+ models, and `ClaimBundle`/`VerifiedClaim` (Spec 01) | Phase 2–4 | Separate from single-transition predicate validity. |

---

## 2. Exact Grammar, Type System, Aggregate Caps & Context ABI (`P0.8`, `P0.15`)

A `CRL` program is a **stateless, pure validation predicate** invoked by Stage 5c of Spec 03's six-stage kernel ([Spec 03 §2.2](03-RESOURCES-AND-AUTHORITY.md#22-state-derived-required-predicates--authoritative-6-stage-execution-pipeline-p07-44)). Every invocation inspects the immutable post-hash materialized `TransitionContext` and returns a terminal `Outcome` (`accept` or `reject(code)`).

### 2.1 Type System (`Ty`) & Alignment with Spec 03 (`P0.8`, `P0.2`)

Every `CRL` expression has a statically checked type from the closed inductive `Ty`, which explicitly includes `OutcomeTy` (`Ty.outcome`) for terminal predicate bodies and aligns all fungible quantities with **Spec 03's canonical `U256`**:

| Type (`Ty`) | Value Type? | Canonical Strict Ledger CBOR Encoding (Spec 00 §2.3) | Usage & Bounds |
| :--- | :---: | :--- | :--- |
| `Bool` | Yes | CBOR simple `false`/`true` (1 B) | Logical truth value. |
| `U64` | Yes | CBOR unsigned int `0 .. 2^64 - 1` (≤ 9 B; exact `bigint` in TS, `UInt64` in Lean) | `effectiveTimeMs`, `authorityCutMs`, object `version`, indices, `VecLen`. |
| `U256` | Yes | **Exact `bstr(32)` unsigned big-endian** (34 B; no leading-zero stripping) | **Sole fungible resource amount type across Specs 03–06 (`P0.8`)**, supply caps, `MulDivFloor`. |
| `Bytes32` | Yes | Exact `bstr(32)` (34 B) | `principalId`, `ObjectId`, `ResourceId`, `logId`, `domainIdHash`, `txId`, `agreementDigest`, `CasRef` digest. |
| `Bytes(maxLen)` | Yes | `bstr` of length `0 .. maxLen` (`1 ≤ maxLen ≤ 4096`) | Bounded datums, capability tags, canonical encoded bytes. |
| `Option(T)` | Yes (if `T` is) | `null` (`None`) or `[1, v]` (`Some(v)`) | Checked arithmetic, safe indexing, optional `arbiter`, `DecodeDatum`. |
| `Record(fields)` | Yes (if all `T_i` are) | Deterministic CBOR map with strictly UTF-8-sorted unique keys (`1 .. 32` fields) | Structural product; field names canonically sorted. |
| `Variant(cases)` | Yes (if all `T_i` are) | 2-element CBOR array `[tagName, payload]` (`1 .. 32` cases, UTF-8-sorted unique tags) | Closed tagged sum; `MatchVariant` statically exhaustive. |
| `Vec(T, maxLen)` | Yes (if `T` is) | Definite-length CBOR array of `0 .. maxLen` elements (`1 ≤ maxLen ≤ 256`) | Statically bounded sequence for total `Fold`. |
| `OutcomeTy` | **No** | Terminal return type only (not serializable inside values or `Val`) | Result type of `Accept`, `Reject(code)`, and `Program.body`. |

**Explicitly excluded types:** `U128` (removed to eliminate Spec 03/04 mismatch — all fungible amounts are `U256`), `f16`/`f32`/`f64` floats, signed arbitrary-precision `BigInt`, unbounded `String`/`Bytes`/`Vec`, pointers/references, closures/higher-order functions, recursive types, mutable references, and hash maps.

**Phase 0–1 Fail-Closed Projection Rule (`P0.8`):** Consistent with [Spec 03 §1.2](03-RESOURCES-AND-AUTHORITY.md#explicit-phase-01-vs-deferred-feature-profile-p08), Phase 0–1 accepts **fungible `U256` resources only** (`amount ≥ 1`, `delegationDepth == 0`, no NFTs, no `DelegateCap`). Before constructing `TransitionContext`, Spec 03 Stage 1b–1c deterministically rejects any deferred or unsupported object shape (`resource:nft_deferred`, `capability:delegation_deferred`, `profile:unsupported_feature`). The `CRL` ABI **never** silently drops, truncates, or erases authority-bearing or resource-bearing fields.

**Canonical `CasRef` Conversion (`P0.2`):** Spec 00 §2.3 encodes `CasRef` as `['cas', bstr(32)]` (rendered `cas:sha256-<64-hex>` at JS/JSON boundaries). When projecting a `CasRef` into `CRL`'s `Bytes32` (such as `OwnershipView.predicateRef`), the host passes its exact 32-byte CAS node digest (the framed CAS leaf hash `programRef` computes, `packages/crl-ref/src/ast.ts`; never a raw unframed blob hash).

### 2.2 Aggregate Type-Expansion, Context & Scratch Limits (`P0.15`)

Finite type bounds alone do not prevent exponential blowup (for example, `Vec(Vec(Bytes(1024), 256), 256)` is finite yet exceeds 67 MiB). `checkType` and `checkProgram` therefore compute exact recursive bounds `typeDepth : Ty → Nat` and `maxSerializedSize : Ty → Nat` and enforce hard protocol ceilings:

```text
typeDepth(Bool | U64 | U256 | Bytes32 | Bytes(_) | OutcomeTy) = 0
typeDepth(Option(T))      = 1 + typeDepth(T)
typeDepth(Vec(T, _))      = 1 + typeDepth(T)
typeDepth(Record(fs))     = 1 + max_{(_, T) ∈ fs} typeDepth(T)
typeDepth(Variant(cs))    = 1 + max_{(_, T) ∈ cs} typeDepth(T)

maxSerializedSize(Bool)           = 1
maxSerializedSize(U64)            = 9
maxSerializedSize(U256)           = 34
maxSerializedSize(Bytes32)        = 34
maxSerializedSize(Bytes(n))       = 5 + n
maxSerializedSize(Option(T))      = 3 + maxSerializedSize(T)
maxSerializedSize(Record(fs))     = 5 + Σ_{(k, T) ∈ fs} (5 + utf8Bytes(k) + maxSerializedSize(T))
maxSerializedSize(Variant(cs))    = 5 + max_{(tag, T) ∈ cs} (5 + utf8Bytes(tag) + maxSerializedSize(T))
maxSerializedSize(Vec(T, maxLen)) = 5 + maxLen * maxSerializedSize(T)
```

| Protocol Static Cap | Phase 0 Default | Where Enforced | Purpose |
| :--- | ---: | :--- | :--- |
| `MAX_TYPE_DEPTH` | `8` | `checkType` (deploy time) | Prevents deep nested `Option`/`Record`/`Variant`/`Vec` trees. |
| `MAX_SERIALIZED_TYPE_BYTES` | `16,384` (16 KiB) | `checkType` on all user/AST-constructed types (`datumTy`, `redeemerTy`, `MkRecord`, `MkVariant`, `EmptyVec`, `NoneOf`, `DecodeDatum`) | Prevents exponential finite-type blowup. |
| `MAX_ENCODE_CANONICAL_BYTES` | `4,096` (4 KiB) | `checkExpr` on `EncodeCanonical(e : T)` | Statically guarantees `EncodeCanonical(e)` fits in `Bytes(4096)` — never overflows `Bytes(maxLen)`! |
| `MAX_DATUM_BYTES` | `4,096` (4 KiB) | Spec 03 Stage 1f/1h & `DecodeDatum` | Bounds per-object Strict Ledger CBOR datum without silent truncation. |
| `MAX_ENCODED_CONTEXT_BYTES` | `65,536` (64 KiB) | `encodeTransitionContext` in both engines; Spec 03 Stage 5c (`bounds:exceeded`) | Hard cap on the serialized `TransitionContext`. |
| `MAX_SCRATCH_BYTES` | `1,048,576` (1 MiB) | `checkProgram` (`staticMaxScratchBytes`) | Keeps evaluation scratch inside the interpreter's fixed 2.75 MiB arena (module memory capped at 4 MiB). |
| `MAX_ENCODED_PROGRAM_BYTES` | `32,768` (32 KiB) | `checkProgram` (TS), `check_program` (WASM), the Lean parity oracle's wire reader | Untaken branches cost no scratch but still occupy the arena as request bytes and decoded tree. Without this bound, a checked 2.7 MB program with 320 untaken literal branches was accepted by Lean and TypeScript and exhausted the WASM arena. |
| Arena exhaustion | refusal `resource:arena_exhausted`, charged the whole fuel limit | `CrlWasmInterpreter` (`arena_status` export); `crlViaInvokeJson` (an `unreachable` trap from `chronolog:wasm`) | The allocator is a pure function of the request bytes, so exhaustion is deterministic under the pinned module and is never a `HostFaultError`. In the kernel it is a `predicate:fuel_exhausted` refusal. Measured worst case for checked programs on a 64 KiB context: 44.5 % of the 2.75 MiB arena (`conformance/crl-arena.test.ts`); this is measured, not proved. |
| `MAX_AST_NODES` | `4,096` | `checkProgram` | Bounds AST size and `nanoda-lean4.wasm` export size. |
| `MAX_AST_DEPTH` | `64` | `checkProgram` | Guarantees bounded stack depth in `crl-interpreter.wasm`. |
| `MAX_FOLD_NESTING` | `3` | `checkProgram` | Prevents super-polynomial abstract step blowup. |
| `MAX_TX_INPUTS` / `MAX_TX_REFS` / `MAX_TX_OUTPUTS` | `32` / `32` / `32` | Spec 03 Stage 1f & `TransitionContext` | Bounds transaction vectors. |
| `MAX_TX_DELTAS` / `MAX_TX_SIGNERS` / `MAX_TX_EXPORTS` | `16` / `16` / `8` | Spec 03 Stage 1f & `TransitionContext` | Bounds resource deltas, ML-DSA-65 signers, and admitted exports. |
| `MAX_CAPS_SNAPSHOT` | `256` | `encodeTransitionContext`; `staticMaxSteps` of `CtxHasCap` | Bounds `ctx.caps`. |

*(Built-in top-level context collections such as `CtxInputs : Vec(ObjectView, 32)` are bounded element-wise by `maxSerializedSize(ObjectView) = 6,235 B ≤ 16,384 B` and collectively by `MAX_ENCODED_CONTEXT_BYTES = 65,536 B`; calling `EncodeCanonical(CtxInputs)` is statically rejected because `maxSerializedSize(Vec(ObjectView, 32)) > 4,096 B`.)*

### 2.3 Complete Expression Grammar (`Expr`) & Typing Rules (`P0.15`)

Every constructor below appears verbatim in the Lean 4 `inductive Expr` (`CrlAst.lean`, §3.2), in `packages/crl-ref/src/ast.ts` and in `crates/crl-interpreter/src/ast.rs` — there are zero omitted productions or prose-only extensions:

```text
Expr ::=
  -- Literals & Bindings
  | LitBool(b : Bool)
  | LitU64(n : U64)
  | LitU256(n : Nat)                                  -- checkExpr requires n < 2^256
  | LitBytes32(b32 : Bytes)                           -- checkExpr requires b32.size == 32
  | LitBytes(bs : Bytes, maxLen : Nat)                -- checkExpr requires bs.size <= maxLen <= 4096
  | Var(deBruijnIdx : Nat)
  | LetBind(e1 : Expr, body : Expr)                   -- e1 : T1 (value ty); body checked in T1 :: Γ

  -- Control Flow (all total, exhaustive, polymorphic over value types AND OutcomeTy)
  | Ite(cond : Expr, thenE : Expr, elseE : Expr)
  | MatchOption(scrutinee : Expr, noneE : Expr, someBody : Expr)
      -- scrutinee : Option(T); noneE : R; someBody checked in T :: Γ -> R (Var(0) = payload : T)
  | MatchVariant(scrutinee : Expr, branches : List Expr)
      -- scrutinee : Variant([(tag_0, T_0), ..., (tag_{k-1}, T_{k-1})])
      -- branches.length == k; EVERY branch_i checked in T_i :: Γ -> R (Var(0) = payload : T_i)

  -- Constructors & Projections
  | NoneOf(innerTy : Ty)                              -- value ty, checkType(Option(innerTy))
  | SomeOf(e : Expr)                                  -- e : T (value ty) -> Option(T)
  | MkRecord(ty : Ty, fields : List Expr)
      -- EXPLICIT record type annotation `ty = Record([(k_0, T_0), ..., (k_{m-1}, T_{m-1})])`
      -- checkType(ty); fields.length == m; each fields[i] : T_i
  | GetField(recE : Expr, fieldIdx : Nat)             -- recE : Record(fs), fieldIdx < fs.length -> fs[fieldIdx].2
  | MkVariant(variantTy : Ty, tagIdx : Nat, payloadE : Expr)
      -- variantTy = Variant(cs); checkType(variantTy); tagIdx < cs.length; payloadE : cs[tagIdx].2
  | EmptyVec(elemTy : Ty, maxLen : Nat)               -- checkType(Vec(elemTy, maxLen))
  | VecLen(vecE : Expr)                               -- Vec(T, N) -> U64
  | VecGet(vecE : Expr, idxE : Expr)                  -- Vec(T, N) × U64 -> Option(T)

  -- Bounded Iteration (ONLY looping construct in CRL)
  | Fold(vecE : Expr, initE : Expr, stepBody : Expr)
      -- vecE : Vec(T, maxLen), initE : Acc (value ty)
      -- stepBody checked in T :: Acc :: Γ -> Acc (Var(0) = elem : T, Var(1) = acc : Acc)
      -- nesting depth <= MAX_FOLD_NESTING (3)

  -- Equality, Ordering & Short-Circuit Boolean Logic
  | Eq(a : Expr, b : Expr)                            -- a, b : T (same value ty) -> Bool
  | Lt(a : Expr, b : Expr)                            -- a, b : U64 OR both U256 -> Bool
  | Le(a : Expr, b : Expr)                            -- a, b : U64 OR both U256 -> Bool
  | Not(a : Expr)                                     -- Bool -> Bool
  | And(a : Expr, b : Expr)                           -- Bool × Bool -> Bool (short-circuiting)
  | Or(a : Expr, b : Expr)                            -- Bool × Bool -> Bool (short-circuiting)

  -- Checked Arithmetic (never traps; returns Option(same IntTy))
  | AddChecked(a : Expr, b : Expr)                    -- U64/U256 -> Option(same)
  | SubChecked(a : Expr, b : Expr)                    -- U64/U256 -> Option(same) (None on underflow)
  | MulChecked(a : Expr, b : Expr)                    -- U64/U256 -> Option(same) (None on overflow)
  | DivFloor(a : Expr, b : Expr)                      -- U64/U256 -> Option(same) (None if b == 0)
  | MulDivFloor(a : Expr, b : Expr, denom : Expr)     -- exact unbounded (a * b) / denom -> Option(same)
  | WidenU64ToU256(e : Expr)                          -- U64 -> U256 (lossless)

  -- Cryptography, Canonical Encoding & Bounded Datum Decoding
  | Sha256(bytesE : Expr)                             -- Bytes(N) or Bytes32 -> Bytes32
  | EncodeCanonical(e : Expr)
      -- e : T (value ty) with STATIC check `maxSerializedSize(T) <= 4096`
      -- returns `Bytes(maxSerializedSize(T))` encoded in Strict Ledger CBOR
  | DecodeDatum(targetTy : Ty, bytesE : Expr)
      -- EXPLICIT production: targetTy is value ty with checkType(targetTy) & maxSerializedSize(targetTy) <= 4096
      -- bytesE : Bytes(N) -> Option(targetTy) (Strict Ledger CBOR decode + canonical round-trip check)

  -- Read-Only TransitionContext Inspection
  | CtxTarget                                         -- -> TargetView (Input | OutputInit | ResourceDelta)
  | CtxRedeemer                                       -- -> program.redeemerTy (from TransitionContext.redeemerVal)
  | CtxInputs                                         -- -> Vec(ObjectView, 32)
  | CtxRefInputs                                      -- -> Vec(ObjectView, 32)
  | CtxOutputs                                        -- -> Vec(OutputView, 32)
  | CtxResourceDeltas                                 -- -> Vec(ResourceDeltaView, 16)
  | CtxSigners                                        -- -> Vec(Bytes32, 16)
  | CtxHasCap(principalE : Expr, capTagE : Expr)      -- Bytes32 × Bytes(64) -> Bool (membership in ctx.caps)
  | CtxEffectiveTimeMs                                -- -> U64 (the fact's effectiveTimeMs = signed authorTime)
  | CtxAuthorityCutMs                                 -- -> U64 (the intent's authorityCutMs: the authority domain's final cut, author time ms)
  | CtxLogId                                          -- -> Bytes32
  | CtxDomainIdHash                                   -- -> Bytes32
  | CtxTxId                                           -- -> Bytes32
  | CtxCertifiedExports                               -- -> Vec(ExportView, 8)

  -- Terminal Outcome (ONLY valid at type OutcomeTy)
  | Accept                                            -- -> OutcomeTy
  | Reject(code : U32)                                -- -> OutcomeTy
```

#### Selected Typing Judgment Rules (`Γ; P ⊢ e : τ`)

* **Value-type discipline (`isValueTy`):** `LetBind` requires `Γ; P ⊢ e1 : τ₁` with `isValueTy τ₁ = true`, and `τ₁ :: Γ; P ⊢ body : τ₂` (where `τ₂` may be a value type or `OutcomeTy`). `SomeOf`, `MkRecord`, `MkVariant`, `EmptyVec`, `Fold` (both element and accumulator), `Eq`, `EncodeCanonical`, and `DecodeDatum` all require `isValueTy = true`. Thus `OutcomeTy` can never escape into data values.
* **Branching into `OutcomeTy`:** `Ite`, `MatchOption`, and `MatchVariant` allow any common result type `R : Ty` (including `R = OutcomeTy`), provided every branch has exact type `R`.
* **Exact `MatchVariant` payload binding:** If `Γ; P ⊢ scrut : Variant([(tag_0, T_0), ..., (tag_{k-1}, T_{k-1})])`, then `branches.length == k` and for every `i < k`, `T_i :: Γ; P ⊢ branches[i] : R` — inside `branches[i]`, `Var(0)` is unconditionally bound to the matched variant's payload of type `T_i` (shifting outer bindings by `+1`).
* **Explicit `MkRecord` type annotation:** `MkRecord(ty, fields)` carries `ty = Record(fs)` explicitly so the record's canonical sorted field labels and types are locally determined without bidirectional type inference.
* **Statically bounded `EncodeCanonical`:** `Γ; P ⊢ e : T`, `isValueTy T = true`, and `maxSerializedSize(T) ≤ 4096` ⇒ `Γ; P ⊢ EncodeCanonical(e) : Bytes(maxSerializedSize(T))`. No runtime truncation or overflow is possible.
* **Explicit `DecodeDatum`:** `isValueTy targetTy = true`, `checkType(targetTy) = ok`, `maxSerializedSize(targetTy) ≤ 4096`, and `Γ; P ⊢ bytesE : Bytes(N)` ⇒ `Γ; P ⊢ DecodeDatum(targetTy, bytesE) : Option(targetTy)`. At runtime, `DecodeDatum` decodes Strict Ledger CBOR, checks canonical re-encoding equality and exact schema conformance to `targetTy`, and returns `Some(v)` or `None` (never traps).

### 2.4 Built-In Context Record Views & `OutputInit` Semantics (`P0.8`, `P0.15`)

All built-in views use canonical UTF-8 sorted field names and variant tags, and mirror [Spec 03 §1.4 & §2.1](03-RESOURCES-AND-AUTHORITY.md) without erasing any authority-bearing or resource-bearing field:

```text
type UnitTy = Record { _unit : Bool }

type ResourceEntryView = Record {
  amount     : U256,        -- exact U256 fungible quantity (Spec 03 §1.2; strictly > 0)
  resourceId : Bytes32,
}

-- Canonical 4-variant OwnershipGuard matching Spec 03 §1.4 (UTF-8 sorted tags)
type OwnershipView = Variant {
  Immutable         : UnitTy,
  OwnedByPredicate  : Record { checkOnInit : Bool, paramsDigest : Bytes32, predicateRef : Bytes32 },
  OwnedByPrincipal  : Bytes32,
  SharedByPredicate : Record { domainIdHash : Bytes32, paramsDigest : Bytes32, predicateRef : Bytes32 },
}

-- Canonical ProposedIdentity matching Spec 03 §2.1 (UTF-8 sorted tags)
type ProposedIdentityView = Variant {
  Fresh     : UnitTy,
  Successor : U64,          -- inputIndex into CtxInputs
}

-- Exact invocation target matching Spec 03 §2.2 RequiredPredicates (UTF-8 sorted tags)
type TargetView = Variant {
  Input         : U64,      -- consumedInputs[idx] (consume mode)
  OutputInit    : U64,      -- proposedOutputs[idx] (init mode)
  ResourceDelta : U64,      -- resourceDeltas[idx] (mint/burn policy mode)
}

type ProvenanceView = Record {
  createdTxId        : Bytes32,
  originDomainIdHash : Bytes32,
  originLogId        : Bytes32,
}

type ObjectView = Record {
  datumBytes    : Bytes(4096),
  datumHash     : Bytes32,
  hasCapability : Bool,     -- explicit capability flag (never silently erased)
  objectId      : Bytes32,
  ownership     : OwnershipView,
  provenance    : ProvenanceView,
  resources     : Vec(ResourceEntryView, 16),
  version       : U64,
}

type OutputView = Record {
  datumBytes    : Bytes(4096),
  datumHash     : Bytes32,
  hasCapability : Bool,
  identity      : ProposedIdentityView,
  objectId      : Bytes32,  -- post-hash materialized ObjectId (Spec 03 §2.1, zero circularity)
  ownership     : OwnershipView,
  resources     : Vec(ResourceEntryView, 16),
  version       : U64,      -- 0 for Fresh; prev.version + 1 for Successor
}

type ResourceDeltaView = Record {
  amount                 : U256,
  authorizingCapObjectId : Bytes32,
  direction              : Variant { Burn : UnitTy, Mint : UnitTy },
  resourceId             : Bytes32,
}

type ExportView = Record {
  certifiedThroughMs : U64,      -- coverage.certificate.cut.finalThroughMs of the export's final-cut coverage (authored-order lane)
  claimTypeHash      : Bytes32,
  exportId           : Bytes32,
  payloadDigest      : Bytes32,
  sourceDomainIdHash : Bytes32,
  sourceLogId        : Bytes32,
}
```

#### Exact Invocation Entry, `CtxTarget`, `CtxRedeemer` & `OutputInit` Semantics

Each `CRL` `Program` declares `(version, datumTy, redeemerTy, body)` where `body` type-checks to `OutcomeTy` in initial environment `[redeemerTy, datumTy]` (`Var(0) = redeemer`, `Var(1) = targetDatum`; `CtxRedeemer` also evaluates directly to `ctx.redeemerVal : redeemerTy`).

The kernel builds the context (`predicateContext`, `packages/ledger-program/src/kernel.ts`) and decodes the target's datum and redeemer before any evaluation. A datum that does not decode as `prog.datumTy` refuses with `predicate:bad_datum`; a redeemer that does not decode as `prog.redeemerTy` with `predicate:bad_redeemer`. Neither reaches the interpreter. The target datum is:

1. **`TargetView.Input(inIdx)` (consume mode):** `inputs[inIdx].datum`.
2. **`TargetView.OutputInit(outIdx)` (output-initialization mode):** the materialized `outputs[outIdx].datum`. Invoked whenever `proposedOutputs[outIdx].ownership` is `sharedByPredicate`, or `ownedByPredicate` with `checkOnInit === true` (Spec 03 §2.2). There is no consumed self object; the predicate inspects `CtxTarget` and `VecGet(CtxOutputs, outIdx)` to verify the new object's guard, resources, `hasCapability` and creation authorization (e.g. `escrow_v1`'s `Init` branch, §6.2).
3. **`TargetView.ResourceDelta(deltaIdx)` (issuance/burn policy mode):** always `encodeLedgerCbor(UnitTy value)`; a policy program must declare `datumTy = UnitTy`. Invoked when the delta's `ResourceDescriptor.policyPredicateRef !== null`.

`CtxRefInputs` is the object read-only refs, except for `escrow_v1`, which sees the fact's verified agreements instead (Spec 03 §2.4). `ctx.caps` is the binding config's scope capabilities plus any `ReleaseCap` grant (Spec 03 §2.4).

At the interpreter boundary (`evalProgram` with a redeemer, and `crl-interpreter.wasm`), the request carries the redeemer bytes as well as `redeemerVal`; the interpreter refuses (`type:mismatch`) unless the bytes are the canonical encoding of `redeemerVal`, and checks the program and context types before charging any step.


### 2.5 Explicitly Excluded from `CRL` v1

To keep the formal core small, parallelizable, and immune to reentrancy:
1. **No synchronous mutable subcalls** — multi-party workflows compose at the `TransitionIntent` level, where every state-derived predicate inspects the exact same frozen post-hash `TransitionContext`.
2. **No mutable callbacks or read-only reentrancy** — predicates never observe partially mutated state.
3. **No dynamic code loading or higher-order closures** — every predicate is a closed `CRL` AST pinned by `programRef` in CAS.
4. **No ambient state reads** — predicates read only `TransitionContext` (`inputs`, `refInputs`, `outputs`, `resourceDeltas`, `certifiedExports`, `signers`, and `caps`).
5. **No unbounded recursion or `while` loops** — every iteration is a `Fold` over a finite `Vec(T, maxLen)`.

---

## 3. Structurally Total Lean 4 Semantics, Exact Cumulative Cost & Fixed Interpreter

### 3.1 Three Strictly Separated Semantic & Resource Layers (`P0.15`)

1. **Layer A — Total evaluator.** `evalExpr` / `evalProgram` in `formal/lean/ChronologLedger/CrlEval.lean`, `packages/crl-ref/src/eval.ts`, and `crates/crl-interpreter/src/eval.rs`. There is no evaluation fuel parameter: the Lean evaluator compiles a checked program (`checkProgram`, `CrlAst.lean`) into a `Plan` by recursion on the checked tree's depth, and folds run over finite vectors.
2. **Layer B — Exact cumulative cost.** `stepCostExpr`, `staticMaxSteps` and `staticMaxScratchBytes` (`CrlEval.lean`; `packages/crl-ref/src/ast.ts` and `eval.ts`). The Lean plan carries its cost in its type (`Measured α limit`, a step count with a proof that it is at most `limit`), so `step_cost_sound` (`Theorems.lean`) proves `stepCostExpr ctx env checked ≤ staticMaxSteps checked` by construction. A binding admits only programs whose static bounds fit (`checkProgram`, §2.2). The cost of an evaluation is its CRL **statement fuel**; a predicate's `fuelLimit` caps it.
3. **Layer C — Operational metering.** Statement fuel bounds the abstract step model only. Chronolog's page-log fold separately meters each fact against its fixed fuel (1,000,000 at `a20f857a`), charging one fuel per WASM instruction of any `chronolog:wasm` call (§5.1).

### 3.2 Lean 4 Model and Cost Semantics (`formal/lean/ChronologLedger/`)

* `CrlAst.lean` declares `Ty` and `Expr` with exactly the constructors of §2.1 and §2.3 (lowerCamelCase: `litBool` … `reject`), `Program { version, datumTy, redeemerTy, body }`, the views of §2.4 (`objectTy`, `outputTy`, `targetTy`, …), `checkType`, `checkProgram`, and the canonical program encoding (`Program.encode`, `chronolog-crl-ast/v1`) with its CAS leaf digest `Program.ref` (the same digest as crl-ref's `programRef`).
* `CrlEval.lean`: a value is its schema-checked canonical CBOR tree (`Val := CborVal`). `TransitionContext` has the fields `target`, `redeemerVal`, `targetDatumVal`, `logId`, `domainIdHash`, `txId`, `authorityCutMs`, `effectiveTimeMs`, `inputs`, `refInputs`, `outputs`, `resourceDeltas`, `signers`, `caps`, `certifiedExports` (the same fields as crl-ref's `TransitionContext`). `evalProgram p ctx` returns `.typeErr` unless `checkProgram p` succeeds and `checkContext p ctx` holds, then evaluates under `[ctx.redeemerVal, ctx.targetDatumVal]`.
* `EscrowV1.lean`: `escrow_v1`, node for node the tree of `packages/ledger-program/src/escrow.ts`, so `escrow_v1.ref = ESCROW_V1_REF`.

Not proved: type safety (that a checked program on a checked context never returns `.typeErr`) and the scratch bound. Both are obligations.

The cost semantics, as all three implementations charge it (crl-ref's `interpret` charges 1 per node, 4 for `mulDivFloor`, plus the extra work below). The block states the charge per construct; in `CrlEval.lean`, `stepCostExpr ctx env e` is the step count of the compiled plan, `((plan e).run ctx env).steps`, and `staticMaxSteps e` is the plan's `limit`:

```text
/-- Exact cumulative abstract step cost for executing `e` under `(ctx, env)`.
    Every subexpression and every fold iteration contributes additively. -/
def stepCostExpr (ctx : TransitionContext) (env : List Val) : Expr → Nat
  | .litBool _ | .litU64 _ | .litU256 _ | .litBytes32 _ | .litBytes _ _
  | .var _ | .noneOf _ | .emptyVec _ _ | .accept | .reject _
  | .ctxTarget | .ctxRedeemer | .ctxInputs | .ctxRefInputs | .ctxOutputs
  | .ctxResourceDeltas | .ctxSigners | .ctxEffectiveTimeMs | .ctxAuthorityCutMs
  | .ctxLogId | .ctxDomainIdHash | .ctxTxId | .ctxCertifiedExports => 1
  | .letBind e1 body =>
      let c1 := stepCostExpr ctx env e1
      match evalExpr ctx env e1 with
      | .ok v1 => 1 + c1 + stepCostExpr ctx (v1 :: env) body
      | _      => 1 + c1
  | .ite cond t e =>
      let cc := stepCostExpr ctx env cond
      match evalExpr ctx env cond with
      | .ok (.vBool true)  => 1 + cc + stepCostExpr ctx env t
      | .ok (.vBool false) => 1 + cc + stepCostExpr ctx env e
      | _                  => 1 + cc
  | .matchOption scrut noneE someBody =>
      let cs := stepCostExpr ctx env scrut
      match evalExpr ctx env scrut with
      | .ok .vNone     => 1 + cs + stepCostExpr ctx env noneE
      | .ok (.vSome v) => 1 + cs + stepCostExpr ctx (v :: env) someBody
      | _              => 1 + cs
  | .matchVariant scrut branches =>
      let cs := stepCostExpr ctx env scrut
      match evalExpr ctx env scrut with
      | .ok (.vVariant idx payload) =>
          match branches[idx]? with
          | some br => 1 + cs + stepCostExpr ctx (payload :: env) br
          | none    => 1 + cs
      | _ => 1 + cs
  | .someOf e | .getField e _ | .mkVariant _ _ e | .vecLen e | .not e | .widenU64ToU256 e =>
      1 + stepCostExpr ctx env e
  | .mkRecord _ fields =>
      1 + fields.foldl (fun acc f => acc + stepCostExpr ctx env f) 0
  | .vecGet a b | .lt a b | .le a b
  | .addChecked a b | .subChecked a b | .mulChecked a b | .divFloor a b =>
      1 + stepCostExpr ctx env a + stepCostExpr ctx env b
  | .eq a b =>
      let ca := stepCostExpr ctx env a
      let cb := stepCostExpr ctx env b
      match evalExpr ctx env a, evalExpr ctx env b with
      | .ok va, .ok vb => 1 + ca + cb + valEqWork va vb
      | _, _           => 1 + ca + cb
  | .and a b =>
      let ca := stepCostExpr ctx env a
      match evalExpr ctx env a with
      | .ok (.vBool true) => 1 + ca + stepCostExpr ctx env b
      | _                 => 1 + ca
  | .or a b =>
      let ca := stepCostExpr ctx env a
      match evalExpr ctx env a with
      | .ok (.vBool false) => 1 + ca + stepCostExpr ctx env b
      | _                  => 1 + ca
  | .mulDivFloor a b d =>
      4 + stepCostExpr ctx env a + stepCostExpr ctx env b + stepCostExpr ctx env d
  | .sha256 bytesE =>
      let cb := stepCostExpr ctx env bytesE
      let blocks := match evalExpr ctx env bytesE with
        | .ok (.vBytes b)   => (b.size + 63) / 64 + 1
        | .ok (.vBytes32 _) => 1
        | _                 => 0
      1 + cb + blocks * 16
  | .encodeCanonical e =>
      let ce := stepCostExpr ctx env e
      let bytes := match evalExpr ctx env e with
        | .ok v => (encodeStrictLedgerCborVal v).size
        | _     => 0
      1 + ce + bytes
  | .decodeDatum _ bytesE =>
      let cb := stepCostExpr ctx env bytesE
      let bytes := match evalExpr ctx env bytesE with
        | .ok (.vBytes b) => b.size
        | _               => 0
      1 + cb + bytes * 2
  | .ctxHasCap pE tagE =>
      1 + stepCostExpr ctx env pE + stepCostExpr ctx env tagE + ctx.caps.length
  | .fold vecE initE stepBody =>
      let cv := stepCostExpr ctx env vecE
      let ci := stepCostExpr ctx env initE
      match evalExpr ctx env vecE, evalExpr ctx env initE with
      | .ok (.vVec xs), .ok initVal =>
          let rec loop : List Val → Val → Nat → Nat
            | [], _, total => total
            | x :: rest, acc, total =>
                let iterCost := 2 + stepCostExpr ctx (x :: acc :: env) stepBody
                match evalExpr ctx (x :: acc :: env) stepBody with
                | .ok nextAcc => loop rest nextAcc (total + iterCost)
                | _           => total + iterCost
          1 + cv + ci + loop xs initVal 0
      | _, _ => 1 + cv + ci
```

`staticMaxSteps` replaces runtime values with their static upper bounds (`maxLen` for `Fold`, `max` across branches for `Ite`/`MatchOption`/`MatchVariant`, `maxSerializedSize(ty)` for `Eq`/`Sha256`/`EncodeCanonical`/`DecodeDatum`, and `MAX_CAPS_SNAPSHOT` for `CtxHasCap`).

### 3.3 Canonical CAS Encoding (`chronolog-crl-ast/v1`) & the Interpreter (`crl-interpreter.wasm`)

A `CRL` program is stored as a canonical Strict Ledger CBOR array `['chronolog-crl-ast/v1', version, datumTy, redeemerTy, body]` (`encodeProgram` / `decodeProgram`, `packages/crl-ref/src/ast.ts`), the body as a pre-order stream of opcode tags and operands. **`programRef`** is the Chronolog CAS leaf hash `SHA-256(encodeUtf8LenPrefixed('chronolog/cas/v1') || 0x00 || encodeLedgerCbor([bstr(program), []]))`, never a raw content SHA-256.

**`crl-interpreter.wasm`** (`crates/crl-interpreter/`, 1,391 lines of `#![no_std]` Rust):

* **Build:** `wasm32-unknown-unknown`, toolchain pinned by `rust-toolchain.toml` (1.94.1), `opt-level = "s"`, LTO, `panic = "abort"`, `-C target-feature=-simd128`, maximum memory 4 MiB. `scripts/check-crl-wasm.sh` builds it twice and checks the bytes reproduce; hosts pin `CRL_INTERPRETER_SHA256` (`packages/runtime/src/wasm-interpreter.ts`).
* **Float-free check:** `assertFloatFreeWasm` (`wasm-interpreter.ts`) rejects any float type or instruction, including in unreachable code, and any import (`float_forbidden`, `WASM imports forbidden`).
* **Imports:** none. SHA-256 and U256 arithmetic are inside the module.
* **Exports:** `memory`, `alloc(len) -> ptr`, `reset()`, `arena_status() -> u64` (bit 32: an allocation was refused; low 32 bits: arena high-water mark), `eval_crl(req_ptr, req_len) -> u64`, and `eval_crl_json(req_ptr, req_len) -> u64`. Results are packed `(ptr << 32) | len`. The arena is a fixed 2.75 MiB static region reset per call.
* **Request:** the Strict Ledger CBOR map `{ program, context, redeemer, fuelLimit }` (`encodeCrlRequest`, `packages/ledger-program/src/crl-call.ts`): the program array, the context array (`encodeTransitionContext`), the redeemer bytes, and the statement-fuel limit.
* **Response:** `{ ok, result, code, fuelUsed }`: `ok: true` with `result = { tag: 'accept' }` and `code = null`, or `ok: false` with `result = null` and `code` one of `predicate:rejected(<n>)`, `fuel:exhausted`, `type:mismatch`, `cbor:invalid`.
* **`eval_crl_json`** takes and returns the same bytes as a JSON string of lowercase hex, for `chronolog:wasm`'s `invokeJson`. TODO(upstream: a byte-ABI `chronolog:wasm` invoke that reports traps by kind; then call `eval_crl` and read `arena_status`).

**Fault versus refusal** (`toRunResult`, `crl-call.ts`): accept and `predicate:rejected(n)` are outcomes; `fuel:exhausted` or arena exhaustion with `fuelUsed = fuelLimit` is `predicate:fuel_exhausted`; any other response, or a response claiming more fuel than the limit, is a `HostFaultError`. Through `chronolog:wasm`, a trap whose message is `unreachable` is arena exhaustion; Chronolog's own fuel or stack exhaustion ends the whole fact (`vm:fuel_exhausted`, `vm:stack_exhausted`) and is rethrown.

**Phase 3 designs (`CR-6`, `P0.16`), no code:** upstream `wasm-instrumentation.ts` injects float scratch locals; under `forbidFloats: true` (`profile: 'wasm-strict'`) the upstream validator and instrumenter must reject every float type and instruction in all sections (including dead code), emit no float scratch locals, re-validate the instrumented bytes, and key the instrumentation cache on `{ forbidFloats, instrumenterVersion, maxMemoryBytes, maxCallDepth }`. On Cloudflare `workerd`, which imports a precompiled `WebAssembly.Module` whose bytes cannot be re-hashed at runtime (`workerd-plugin.ts:42–68`), the interpreter and `nanoda-lean4.wasm` would be pinned by a signed static build manifest (`WasmArtifactManifest = { artifactId, profile: 'wasm-strict', sha256, toolchainVersion, instrumenterVersion, staticImportId }`) checked at bundle time.

### 3.4 Alignment with Spec 03's Six-Stage Kernel (`§4.5`)

Spec 04 defines no pipeline of its own. `CRL` runs inside Stage 5 of [Spec 03 §2.2](03-RESOURCES-AND-AUTHORITY.md)'s kernel, after Stages 1–4 (codec, profile, domain, bounds and identity; authority and signatures; existence, ownership class and capabilities; conservation). In Stage 5 the kernel lists `RequiredPredicates(S, tx)` and matches it against `redeemersByTarget` (5b), then for each predicate in order (5c) fetches the program (built in, or carried in the fact), decodes the target datum and redeemer, builds the `TransitionContext` (≤ 64 KiB encoded) and evaluates it under the redeemer's `fuelLimit` with the engine the binding config names. Every predicate must accept. For an accepted `escrow_v1` input the kernel then checks the payout and emits the payout effect (5d). Stage 6 commits; a rejection leaves the state unchanged.

---

## 4. Trusted On-Log Proof Verification (`nanoda-lean4.wasm`, `chronolog-proof-cert/v2`, Phase 3 / `CR-6`)

### 4.1 Honest Audit of Current Upstream `wasi-checker` (`P0.16`)

Inspecting upstream [`C/specs/lean/wasi-checker/src/main.rs:270–323`](file:///home/werg/chronolog/specs/lean/wasi-checker/src/main.rs#L270-L323) reveals **three critical gaps** that make the current checker **unsound** for direct `CRL` AST binding without extension:

1. **Theorem-name-only checking:** `main.rs` checks `Some(Declar::Theorem { .. }) => checked.push(req.clone())` — it verifies only that a declaration with the requested name is *some* theorem, **never checking its proposition**! A type-correct `theorem release_safe : True := trivial` passes upstream verification today.
2. **Unauthenticated string literal checks:** `main.rs` compares raw string literals (`semanticsHash`), which an attacker can copy into an export containing a completely different spoofed `CRL.evalProgram` definition (and which also rejects constant references such as `def semanticsHash := CRL.SEMANTICS_EXPORT_SHA256`).
3. **Closed JS-only certificate schema:** [`C/packages/records/src/verification-objects.ts:85–95,268–295`](file:///home/werg/chronolog/packages/records/src/verification-objects.ts#L85-L95) enforces a closed JS Stage-A `chronolog-proof-cert/v1` shape (`srcRef`, `contractHash`, `bodyHash`). Overloading `v1` with incompatible `CRL` fields breaks existing validators.

### 4.2 Extended Trusted Verifier Acceptance Relation (Phase 3 / `CR-6`)

To close `P0.16` cleanly, Phase 3 (`CR-6`) upgrades `specs/lean/wasi-checker/` (`nanoda-lean4.wasm`) so the **trusted verification boundary** establishes all six properties together before accepting a `CRL` proof certificate:

```text
Trusted Acceptance Relation: verifyCrlProofCert(domainPolicy, cert, leanExportBytes, programAstBytes)
  1. Pinned Semantic Environment Check
       • The exact compiled declaration graph & digest of `ChronologLedger.CRL` (`CrlAst`, `CrlEval`)
         is compiled into / pinned inside `nanoda-lean4.wasm`.
       • Every referenced declaration in the `ChronologLedger.CRL.*` namespace inside `leanExportBytes`
         MUST match the pinned semantic environment identically (never trusted via a string literal!).
  2. Canonical AST Extraction & CAS Hash Binding (Inside Trusted Checker)
       • Locate `Chronolog.Verified.<contractName>.program` in the checked export environment and
         verify its exact type is `ChronologLedger.CRL.Program`.
       • Quote / extract the closed constructor AST term directly inside the trusted checker into
         canonical `chronolog-crl-ast/v1` Strict Ledger CBOR bytes.
       • Verify byte-for-byte equality with `programAstBytes` AND verify
         `computeCasNodeHash(programAstBytes) === cert.target.programRef`.
  3. Exact Policy-Supplied Theorem Proposition Equality
       • The DOMAIN POLICY (NEVER the certificate!) supplies the required list of
         `(theoremName, expectedPropTemplate(program))` obligations for the domain's contract class.
       • For each required obligation, `nanoda-lean4.wasm` constructs `expectedPropTemplate(program)`
         over the checked `program` constant and verifies exact structural/definitional equality
         against the theorem's verified Lean type in the export.
       • A certificate can NEVER weaken, omit, or substitute its own theorem propositions.
  4. Exact Axiom Allowlist with Authenticated Axiom Types
       • Compute the transitive axiom closure of `program` and every required theorem.
       • Unconditionally forbid `sorryAx`, `Lean.ofReduceBool`, and `Lean.trustCompiler`.
       • Permit only the policy's allowed subset (default: `[]`, or at most `['propext', 'Quot.sound',
         'Classical.choice']`), AND verify each allowed axiom's declared Lean type equals the pinned
         standard Lean 4 kernel axiom type (preventing spoofed axioms sharing a standard name).
  5. Program Static Bounds Check
       • Verify `CRL.checkProgram(extractedAst) = .ok bounds` with `bounds.maxSteps <= domainPolicy.maxSteps`
         and `bounds.maxScratchBytes <= domainPolicy.maxScratchBytes`.
  6. Matching Deployed Interpreter Profile
       • Verify `cert.target.interpreterProfile === domainPolicy.interpreterProfile` (e.g., `'crl-wasm-strict/v1'`)
         and matches the statically pinned `WasmArtifactManifest`.
```

### 4.3 Versioned `chronolog-proof-cert/v2` Schema (`P0.16`, `CR-6`)

Instead of overloading closed `chronolog-proof-cert/v1`, Phase 3 (`CR-6`) defines a clean, versioned **`chronolog-proof-cert/v2`** with an explicit discriminated `target` union:

```ts
export type ProofCertTargetV2 =
  | {
      readonly kind: 'js-stage-a'
      readonly srcRef: CasRef                   // legacy QuickJS source reference
      readonly contractHash: Bytes32
      readonly bodyHash: Bytes32
    }
  | {
      readonly kind: 'crl-ast'
      readonly semanticsEnvDigest: Bytes32      // pinned ChronologLedger.CRL env digest (checked against built-in pin!)
      readonly interpreterProfile: 'crl-wasm-strict/v1'
      readonly programRef: CasRef               // canonical chronolog-crl-ast/v1 CAS node hash
      readonly contractName: string             // namespace Chronolog.Verified.<contractName>
      readonly obligationProfileId: string      // names the domain-policy obligation profile; policy supplies actual props!
    }

export interface ProofCertV2Node {
  readonly format: 'chronolog-proof-cert/v2'
  readonly target: ProofCertTargetV2
  readonly leanExportRef: CasRef                // cas:sha256-... of lean4export artifact
  readonly declaredAxioms: readonly string[]    // subset of policy allowlist; re-computed & type-checked by nanoda
  readonly declaredTheorems: readonly string[]  // must cover EVERY theorem required by domainPolicy(obligationProfileId)
}
```

### 4.4 Three Clean Verification Governance Modes

A domain's binding admission policy (`CR-6`) separates three orthogonal verification modes (decoupling direct proof verification from legacy `requires_builders_and_seals_sealed`):

| Mode | Policy Name | Who Runs Extended `nanoda-lean4.wasm`? | Trust & Recovery Model | Best Fit |
| :--- | :--- | :--- | :--- | :--- |
| **Mode 1** | `direct-nanoda` | **Every replica deterministically** inside binding activation (statically bundled `nanoda-lean4.wasm`, metered by the fact's fuel). | **Zero committee trust, zero challenge window, zero `$builders` dependency.** Missing/invalid cert or mismatched proposition rejects deterministically (`crl:proof_invalid`). | Constitutional `CRL` predicates (`escrow_v1`, transfers, issuance rules). |
| **Mode 2** | `committee-attested` | Pinned verification committee attests `(programRef, certRef, semanticsEnvDigest, obligationProfileId)` via ML-DSA-65 quorum; any replica may re-verify locally. | Committee liveness + independent re-verifiability; avoids heavy Lean exports on constrained edge devices. | Larger multi-module proofs or mobile-first consumer domains. |
| **Mode 3** | `challengeable-derivation` | Optimistic verifier publishes `chronolog-drv/v2`; challengers dispute within bounded window via sealed challenge handler. | Optimistic dispute model (`requires_challenge_handler_sealed` applies *strictly* to Mode 3). | Heavy property suites, TLA+ models, or QuickJS reducers. |

### 4.5 Meaningful Non-Vacuous Proof Obligations (`P0.15`)

Vacuous statements such as `∀ ctx d r, ∃ o, evalProgram prog ctx d r = o` (trivially satisfied by an interpreter that always rejects!) are **explicitly forbidden** as verification obligations. Every `CRL` economic contract profile supplied by domain policy requires five meaningful, non-vacuous theorem classes checked by exact proposition equality:

1. **`wellTypedAndBounded`:** `∃ bounds, CRL.checkProgram program = .ok bounds ∧ bounds.maxSteps ≤ DOMAIN_MAX_STEPS ∧ bounds.maxScratchBytes ≤ DOMAIN_MAX_SCRATCH`.
2. **`noTypeErrAndCostSound`:** For every well-typed `ctx`, `∃ o : Outcome, CRL.evalProgram program ctx = .done o ∧ CRL.stepCostExpr ctx [ctx.redeemerVal, ctx.targetDatumVal] program.body ≤ bounds.maxSteps` (rules out internal semantic guards / `.typeErr` and establishes the cumulative cost bound).
3. **`relationalEquivalence`:** `∀ ctx, CRL.evalProgram program ctx = .done .accept ↔ ContractSpecRelation ctx` — exact **`↔` equivalence** to an independently stated mathematical transition relation (simultaneously proving soundness AND ruling out trivially-rejecting predicates!).
4. **`validTransitionsAccepted`:** Constructive acceptance theorems proving canonical valid instances of every supported transition mode (`Init`, `Release`, `Refund`) return `.done .accept`.
5. **`invalidClassesRejected`:** Explicit rejection theorems proving specific adversarial transition classes return `.done (.reject expectedCode)` — for `escrow_v1`, mandatorily including **two escrows, one payout**, **locked/encumbered beneficiary output**, **post-deadline release**, and **premature unauthorized refund** (§6.3).

---

## 5. Coexistence with QuickJS-NG & Future Rust/Aeneas Path

### 5.1 Two Complementary Execution Tiers Inside One Chronolog Runtime

`CRL` does not replace QuickJS-NG, SQLite-CAS, or `@chronolog/datalog`. Applications assign each domain the agreement and assurance it needs:

```text
┌────────────────────────────────────────────────┐      ┌──────────────────────────────────────────────────┐
│ Collaborative Domain (`collab`)                │      │ Resource Domain (`escrow`)                       │
│ • Ordering: authored order (offline-first)     │      │ • Ordering: authored order, anchor finality      │
│ • Runtime: QuickJS-NG + SQLite-CAS + Datalog   │      │ • Runtime: QuickJS ledger reducer + CRL engine   │
│ • UI: `createLiveView` + per-domain evidence   │      │ • State: ledger topic JSON (Spec 03 §1.3)        │
│ • Commitment: the page log's state root        │      │ • Commitment: the page log's state root          │
└───────────────────────┬────────────────────────┘      └────────────────────────┬─────────────────────────┘
                        │                                                        │
   1. Offline edits converge; parties sign                     2. A signed `TransitionIntent` funds the escrow
      the bilateral agreement `agreementDigest` ────────────────▶ bound to `agreementDigest`
                                                                                 │
   3. Later edits to `collab` change only                      4. The escrow becomes final under its anchor
      `collab`'s topics; the escrow datum and                     policy; a payout's effect was released in
      the `escrow` ledger topic are untouched     ◀────────────── the same fact (Spec 03 §1.3)
```

* **Zero shared mutable state:** A `CRL` predicate never reads a QuickJS domain's tables; it reads the fact's verified agreements (for `escrow_v1`), object read-only refs, and the other context of the signed `TransitionIntent`.
* **Per-domain evidence (`CR-5`):** UI views keep the evidence of each domain separate and never collapse mixed-domain evidence into one verdict (Spec `01`).
* **One fold, two programs:** the escrow domain's `ledger` topic is bound to a pinned QuickJS module, the bundled kernel (`bundleLedgerReducer`, `packages/ledger-program/src/bundle.ts`); the `effects` topic to the closed `chronolog/effects` program. Chronolog's fold runs them per fact in authored order; the ledger has no fold engine of its own ([Spec 00 §3](00-CHRONOLOG-REFACTORS.md)).
* **Predicate engine (`LedgerProgramConfig.predicates`, `packages/ledger-program/src/reducer.ts`):** the signed binding config chooses `'reference'` (crl-ref's evaluator, bundled into the reducer and run inside QuickJS) or `'wasm'` (the pinned `crl-interpreter.wasm`, named by `config.crl`, called through `chronolog:wasm` `invokeJson` with `eval_crl_json`, `crlViaInvokeJson` in `crl-call.ts`). The interpreter is pinned by `CRL_INTERPRETER_SHA256` = `f4cb3a9fbbe76b8710b6739cdf167742418b04ef5d6143216d1bd048a0a9372c` (`packages/runtime/src/wasm-interpreter.ts`). `LedgerSession` binds `'reference'` (`LedgerSession.config`, `packages/runtime/src/ledger-session.ts`). The reason is fuel. Chronolog's page-log fold meters each fact against a fixed 1,000,000 fuel (`fuelBudget`, `log-session.ts` at `a20f857a`). Its cost schedule (the kernel's `DEFAULT_COST_SCHEDULE.weights.wasmOps = 1`) charges every WASM instruction one fuel; that overrides the `WasmSandbox`'s unscheduled rate of 10,000 instructions per fuel (`WASM_INSTRUCTIONS_PER_FUEL`). The escrow predicates take more than twice the budget: `Init` 2,456,702, `Release` 2,384,376 and `Refund` 2,369,796 instructions under the pinned interpreter (measured and pinned in `conformance/transition-parity.test.ts`). A probe binding `predicates: 'wasm'` refused `GV-09`'s funding with `vm:fuel_exhausted: budget 1000000 exceeded`. The ledger's own prolly calls are small by comparison: 50 fuel to fund an escrow and 44 to release it (`conformance/prolly-parity.test.ts`, Spec 03 §1.3). TODO(upstream: a page-log fact fuel budget that admits a CRL wasm call); then page-log bindings can run `'wasm'`. Both engines decide the same 33 transition vectors identically in the kernel and in the Node reducer (`conformance/transition-parity.test.ts`); the QuickJS bundle on a hostless `LogSession` runs `'reference'`.
* **Ordered execution (`P0.9`):** owned and shared objects in ledger domains execute in authored order and count once in the domain's final prefix (Spec 03 §3).

### 5.2 Future Secondary Frontend: `no_std` Rust + `Charon`/`Aeneas` (Post-Phase 4)

Once Phases 0–4 validate `CRL` on real workloads, an optional secondary Rust developer frontend may compile a restricted pure `no_std` Rust DSL (`#[crl_predicate]`) directly to `chronolog-crl-ast/v1` AST bytes (preserving zero dynamic WASM compilation and the exact same `crl-interpreter.wasm` + `nanoda-lean4.wasm` path). Any separate `wasm-strict` compiled-Rust extension remains strictly gated behind an explicit compiler-correspondence admission policy and is never conflated with direct `CRL` AST proofs.

---

## 6. Worked Example: Sound `escrow_v1` Predicate, Lean 4 Theorems & Conformance Suite (`P0.6`)

This worked example implements [Spec 03 §2.4](03-RESOURCES-AND-AUTHORITY.md#24-canonical-escrow-lifecycle-schema--double-satisfaction-elimination-p06)'s exact three-transition escrow lifecycle, closing both the **two escrows, one payout** double-satisfaction attack and the **locked beneficiary output** attack (`P0.6`).

### 6.1 Canonical Schema (Imported Verbatim from Spec 03 §2.4; CRL types in `packages/ledger-program/src/escrow.ts`)

```text
-- Canonical UTF-8 sorted Record matching Spec 03 §2.4 verbatim (U256 amounts!)
type EscrowDatum = Record {
  agreementDigest : Bytes32,        -- SHA-256("chronolog-ledger/agreement/v1" || encodeLedgerCbor(BilateralAgreementCore))
  amount          : U256,           -- Exact U256 locked amount (bstr(32); must be > 0 and equal locked balance)
  arbiter         : Option(Bytes32),
  buyer           : Bytes32,        -- PrincipalId
  deadlineMs      : U64,            -- Compared strictly against the fact's effectiveTimeMs
  resourceId      : Bytes32,        -- Exact ResourceId locked
  seller          : Bytes32,        -- PrincipalId
}

-- Canonical UTF-8 sorted Variant matching Spec 03 §2.4 verbatim (all 3 transitions!)
type EscrowRedeemer = Variant {
  Init    : UnitTy,
  Refund  : UnitTy,
  Release : Record { agreementSignedByBoth : Bool },
}

-- The datum of each `CtxRefInputs` entry escrow_v1 sees: one per agreement carried in the fact,
-- built by the kernel (`agreementView`) only after Spec 03 Stage 2d verified both signatures
type BilateralAgreementDatum = Record {
  agreementDigest : Bytes32,
  amount          : U256,
  arbiter         : Option(Bytes32),
  buyer           : Bytes32,
  deadlineMs      : U64,
  domainIdHash    : Bytes32,
  logId           : Bytes32,
  resourceId      : Bytes32,
  seller          : Bytes32,
  signedByBuyer   : Bool,
  signedBySeller  : Bool,
}
```

### 6.2 Complete `escrow_v1` Predicate (`Init | Release | Refund`, Phase 0–1 Restricted Profile)

Written in readable `CRL` surface syntax. The program itself is the `Expr` tree built in `packages/ledger-program/src/escrow.ts` (`escrow_v1`, `programRef` = `ESCROW_V1_REF`), which `EscrowV1.lean` reproduces node for node; helpers below are inlined there:

```text
-- Canonical predicate rejection codes
const ERR_WRONG_TARGET_MODE            : U32 = 1001u32
const ERR_INVALID_INIT_PARAMS          : U32 = 1002u32
const ERR_AGREEMENT_UNVERIFIED         : U32 = 1003u32
const ERR_INVALID_ESCROW_OUTPUT        : U32 = 1004u32
const ERR_ESCROW_EXPIRED               : U32 = 1005u32
const ERR_RELEASE_UNAUTHORIZED         : U32 = 1006u32
const ERR_REFUND_UNAUTHORIZED_OR_EARLY : U32 = 1007u32
const ERR_RESTRICTED_SHAPE_VIOLATION   : U32 = 1008u32  -- maps to escrow:restricted_shape_violation
const ERR_ENCUMBERED_PAYOUT_REJECTED   : U32 = 1009u32  -- maps to escrow:encumbered_payout_rejected
const ERR_EXACT_PAYOUT_MISMATCH        : U32 = 1010u32

-- Helper 1: true iff `p` is in `ctx.signers()`
fn isSignedBy(signers: Vec(Bytes32, 16), p: Bytes32) -> Bool =
  fold(signers, false, |acc, s| acc || (s == p))

-- Helper 2: true iff `resources` equals exact singleton `[(resourceId, amount)]`
fn hasExactSingleResource(resources: Vec(ResourceEntryView, 16), resId: Bytes32, amt: U256) -> Bool =
  if vecLen(resources) != 1u64 then false
  else match vecGet(resources, 0u64) {
    None    => false,
    Some(r) => (r.resourceId == resId) && (r.amount == amt),
  }

-- Helper 3: true iff `refInputs` contains a verified Immutable BilateralAgreement matching `datum`
fn hasVerifiedAgreementRef(
  refs: Vec(ObjectView, 32), logId: Bytes32, domainIdHash: Bytes32, d: EscrowDatum
) -> Bool =
  fold(refs, false, |found, obj|
    if found then true
    else match obj.ownership {
      Immutable(_) =>
        match decodeDatum(BilateralAgreementDatum, obj.datumBytes) {
          None     => false,
          Some(ag) =>
            (ag.agreementDigest == d.agreementDigest)
            && (ag.logId == logId)
            && (ag.domainIdHash == domainIdHash)
            && (ag.buyer == d.buyer)
            && (ag.seller == d.seller)
            && (ag.arbiter == d.arbiter)
            && (ag.resourceId == d.resourceId)
            && (ag.amount == d.amount)
            && (ag.deadlineMs == d.deadlineMs)
            && ag.signedByBuyer
            && ag.signedBySeller,
        },
      OwnedByPredicate(_)  => false,
      OwnedByPrincipal(_)  => false,
      SharedByPredicate(_) => false,
    })

-- Helper 4: Phase 0-1 Restricted Anti-Double-Satisfaction & Unencumbered Payout Guard (P0.6)
-- Rejects "two escrows, one payout" (1008) AND "locked beneficiary output" (1009)!
fn checkRestrictedPayout(
  inputs: Vec(ObjectView, 32),
  deltas: Vec(ResourceDeltaView, 16),
  outputs: Vec(OutputView, 32),
  beneficiary: Bytes32,
  resId: Bytes32,
  amt: U256
) -> Outcome {
  -- 1. Restricted Phase 0-1 shape: EXACTLY 1 input (this escrow), 0 deltas, EXACTLY 1 output
  if (vecLen(inputs) != 1u64) || (vecLen(deltas) != 0u64) || (vecLen(outputs) != 1u64) then
    reject(ERR_RESTRICTED_SHAPE_VIOLATION)
  else
    match vecGet(outputs, 0u64) {
      None      => reject(ERR_RESTRICTED_SHAPE_VIOLATION),
      Some(out) =>
        -- 2. Output MUST be strictly unencumbered OwnedByPrincipal(beneficiary) with no capability
        match out.ownership {
          OwnedByPrincipal(owner) =>
            if (owner != beneficiary) || out.hasCapability then
              reject(ERR_ENCUMBERED_PAYOUT_REJECTED)
            else if hasExactSingleResource(out.resources, resId, amt) then
              accept
            else
              reject(ERR_EXACT_PAYOUT_MISMATCH),
          Immutable(_)         => reject(ERR_ENCUMBERED_PAYOUT_REJECTED),
          OwnedByPredicate(_)  => reject(ERR_ENCUMBERED_PAYOUT_REJECTED),
          SharedByPredicate(_) => reject(ERR_ENCUMBERED_PAYOUT_REJECTED),
        }
    }
}

-- Predicate Entrypoint (all helpers inline statically to pure first-order CRL.Expr)
predicate escrow_v1(datum: EscrowDatum, redeemer: EscrowRedeemer) -> Outcome {
  let signers  = ctx.signers();
  let inputs   = ctx.inputs();
  let refIn    = ctx.refInputs();
  let outputs  = ctx.outputs();
  let deltas   = ctx.resourceDeltas();
  let nowMs    = ctx.effectiveTimeMs();
  let target   = ctx.target();

  match redeemer {
    -- =========================================================================
    -- Branch 1: Init (Funding — MUST run in OutputInit(outIdx) mode)
    -- =========================================================================
    Init(_) =>
      match target {
        OutputInit(outIdx) =>
          -- 1a. Strictly positive amount, distinct parties, future deadline, buyer signed
          if (datum.amount == 0u256)
             || (datum.buyer == datum.seller)
             || (datum.deadlineMs <= nowMs)
             || !isSignedBy(signers, datum.buyer) then
            reject(ERR_INVALID_INIT_PARAMS)
          else
            -- 1b. A verified agreement (signed by buyer and seller) matching the datum
            if !hasVerifiedAgreementRef(refIn, ctx.logId(), ctx.domainIdHash(), datum) then
              reject(ERR_AGREEMENT_UNVERIFIED)
            else
              -- 1c. Target output is SharedByPredicate in this domain holding exact (resourceId, amount)
              match vecGet(outputs, outIdx) {
                None      => reject(ERR_INVALID_ESCROW_OUTPUT),
                Some(out) =>
                  match out.ownership {
                    SharedByPredicate(s) =>
                      if (s.domainIdHash == ctx.domainIdHash())
                         && !out.hasCapability
                         && hasExactSingleResource(out.resources, datum.resourceId, datum.amount) then
                        accept
                      else
                        reject(ERR_INVALID_ESCROW_OUTPUT),
                    Immutable(_)        => reject(ERR_INVALID_ESCROW_OUTPUT),
                    OwnedByPredicate(_) => reject(ERR_INVALID_ESCROW_OUTPUT),
                    OwnedByPrincipal(_) => reject(ERR_INVALID_ESCROW_OUTPUT),
                  }
              },
        Input(_)         => reject(ERR_WRONG_TARGET_MODE),
        ResourceDelta(_) => reject(ERR_WRONG_TARGET_MODE),
      },

    -- =========================================================================
    -- Branch 2: Release (Settlement to Seller — MUST run in Input(inIdx) mode)
    -- =========================================================================
    Release(rel) =>
      match target {
        Input(_) =>
          -- 2a. Strictly before expiry (disjoint from Refund's `nowMs >= deadlineMs`!)
          if !(nowMs < datum.deadlineMs) then
            reject(ERR_ESCROW_EXPIRED)
          else
            -- 2b. Authorized by buyer (mutual if agreementSignedByBoth), OR arbiter with cap + bilateral agreement
            let buyerOk =
              isSignedBy(signers, datum.buyer)
              && (!rel.agreementSignedByBoth || isSignedBy(signers, datum.seller)
                  || hasVerifiedAgreementRef(refIn, ctx.logId(), ctx.domainIdHash(), datum));
            let arbiterOk = match datum.arbiter {
              None      => false,
              Some(arb) =>
                rel.agreementSignedByBoth
                && isSignedBy(signers, arb)
                && ctx.hasCap(arb, b"scope:arbiter")
                && hasVerifiedAgreementRef(refIn, ctx.logId(), ctx.domainIdHash(), datum),
            };
            if !(buyerOk || arbiterOk) then
              reject(ERR_RELEASE_UNAUTHORIZED)
            else
              -- 2c. Restricted anti-double-satisfaction + unencumbered payout to seller
              --     (on accept the kernel emits the 'escrow.released' payout effect)
              checkRestrictedPayout(inputs, deltas, outputs, datum.seller, datum.resourceId, datum.amount),
        OutputInit(_)    => reject(ERR_WRONG_TARGET_MODE),
        ResourceDelta(_) => reject(ERR_WRONG_TARGET_MODE),
      },

    -- =========================================================================
    -- Branch 3: Refund (Return to Buyer — MUST run in Input(inIdx) mode)
    -- =========================================================================
    Refund(_) =>
      match target {
        Input(_) =>
          -- 3a. At/after deadline OR voluntary seller cancellation (disjoint from Release!)
          if !((nowMs >= datum.deadlineMs) || isSignedBy(signers, datum.seller)) then
            reject(ERR_REFUND_UNAUTHORIZED_OR_EARLY)
          else
            -- 3b. Restricted anti-double-satisfaction + unencumbered payout to buyer
            --     (on accept the kernel emits the 'escrow.refunded' payout effect)
            checkRestrictedPayout(inputs, deltas, outputs, datum.buyer, datum.resourceId, datum.amount),
        OutputInit(_)    => reject(ERR_WRONG_TARGET_MODE),
        ResourceDelta(_) => reject(ERR_WRONG_TARGET_MODE),
      },
  }
}
```

#### Static Cost Note (`P0.15`) & Phase 2+ General Injective Allocation Upgrade

* **No hand-estimated step count (`P0.15`):** static step and scratch bounds for `escrow_v1` come from `checkProgram` (`staticMaxSteps`, `staticMaxScratchBytes`); `EscrowLedger.lean` proves `escrow_program_checks` (the program checks). Measured statement fuel on the golden escrow transitions agrees across Lean, the reference evaluator and the interpreter: `Init` 1,311, `Release` 222, `Refund` 171. `escrow_v1` has **max fold nesting = `1`** (`isSignedBy` over `signers ≤ 16`; `hasVerifiedAgreementRef` over `refInputs ≤ 32`).
* **Payout effect (`P0.17`):** When `escrow_v1` accepts `Release` or `Refund`, the kernel re-checks the payout and emits the payout effect intention (`escrow.released` or `escrow.refunded`, payload `{ kind, txId, escrowObjectId, agreementDigest, beneficiary, resourceId, amount }`), released by `chronolog/effects` in the same fact (Spec 03 §1.3).
* **Phase 2+ General Multi-Escrow Composition (design, no code):** When Phase 2+ enables settling multiple escrows (or adding fee/change outputs) in one `TransitionIntent`, `escrow_v2` lifts the `inputs.len == 1 && outputs.len == 1` restriction by pairing with Spec 03 §2.4's kernel-enforced **injective `payoutOutputIndex`** or **aggregated `PayoutObligation` check** over strictly unencumbered `OwnedByPrincipal(beneficiary)` outputs — preserving mathematical immunity to double-satisfaction under arbitrary transaction composition.

### 6.3 Lean 4 Escrow Theorems and Remaining Obligations

What `formal/lean` proves about `escrow_v1` today (Spec 03 §6.3 has the full table):

| Lean statement | File | What it says |
| :--- | :--- | :--- |
| `escrow_program_checks` | `EscrowLedger.lean` | `checkProgram escrow_v1` succeeds. |
| `escrow_spend_sound`, `escrow_pays_only_parties` | `EscrowLedger.lean` | Over the ledger `transition` with the pinned escrow interpreter: an accepted spend of an escrow pays the seller (release before the deadline) or the buyer (refund at or after the deadline, or seller-signed) exactly the escrowed resource and amount, and nobody else. |
| `escrow_init_input_rejected` | `EscrowLedger.lean` | `Init` against a consumed input is rejected, by evaluating the checked program. |
| `escrow_no_double_satisfaction`, `escrow_no_locked_payout`, `escrow_deadline_boundary` | `Theorems.lean` | The restricted shape, the unencumbered payout and the deadline boundary of the kernel-side escrow decision. |
| `step_cost_sound` | `Theorems.lean` | Statement fuel never exceeds the static bound, for every checked program. |

The contract-proof obligations below are the Phase 3 design for on-log checking by the extended `nanoda-lean4.wasm` (§4.5): stated against `Chronolog.Verified.escrow_v1.program` and checked by exact proposition equality against domain-policy templates. None is stated in Lean yet:

1. `wellTypedAndBounded`: `checkProgram program` succeeds with bounds within the domain's limits.
2. `noTypeErrAndCostSound`: on every well-typed context, `evalProgram` returns `.done o`, within the static step bound.
3. `relationalEquivalence`: `evalProgram program ctx = .done .accept ↔ EscrowSpecRelation ctx d r` for an independently stated relation.
4. `valid_init_accepted`, `valid_release_accepted`, `valid_refund_accepted`: canonical valid instances accept.
5. `two_escrows_one_payout_rejected`, `locked_beneficiary_output_rejected`, `expired_release_rejected`: the adversarial classes reject at the CRL level.
6. A non-interference statement: contexts that agree on target, redeemer, datum, `logId`, `domainIdHash`, `effectiveTimeMs`, inputs, outputs, deltas, signers, caps and the matching agreement give the same outcome. (Edits to a sibling collaborative domain do not change `escrow`'s `TransitionContext` at all: the context holds only the ledger transition and its fact's attachments. `transition_preserves_other_domains` proves the ledger-level counterpart.)

### 6.4 Phase-Aligned Conformance & Verification Gates (Strictly Following Spec 06 §4–§5)

All conformance gates align to **Spec 06's authoritative Phase 0–7 roadmap**. The suites that exercise `CRL` today (`conformance/`, Node only):

* `golden-vectors.test.ts`: the 11 golden vectors (`GV-01`, `02`, `06`–`13`, `18`) against the Lean oracle (`lake exe crl-oracle`), bit for bit.
* `transition-parity.test.ts`: 33 transition vectors (`GV-06` to `GV-12`, `GV-13` at 499/500/501, and per-stage refusals) decided alike by the Lean oracle (where it has the vector), the kernel with the reference evaluator and with `crl-interpreter.wasm`, the Node reducer with `predicates: 'reference'` and `'wasm'`, and the bundled reducer in Chronolog's QuickJS sandbox on a hostless `LogSession` (`'reference'`): in outcome, code and stage everywhere, and in effects, statement fuel and tables root where both sides report them. It also measures the escrow predicates' WASM instructions against the 1,000,000 per-fact fuel (§5.1).
* `arbiter-release-cap.test.ts`: the `ReleaseCap` grant (Spec 03 §2.4) in eight cases, Lean oracle against the kernel with both engines, matching transaction ids, outcomes and codes.
* `wasm-parity.test.ts`: the pinned artifact, the float-free and import-free checks, ABI refusals, `GV-09`–`GV-13` and exact fuel cutoffs, checked arithmetic, SHA-256 blocks and canonical datum decoding against Lean and TypeScript.
* `crl-arena.test.ts`: every checked program fits the arena on the largest context (measured margin), the encoded-program bound, and arena exhaustion as a deterministic refusal charged the whole fuel limit.
* `prolly-parity.test.ts`: the tables tree's roots agree between `chronolog:prolly` in QuickJS and `@chronolog/peer-session` in Node, and its fuel per fact (50 to fund, 44 to release) is pinned.


| Phase | Gate & Implementations Compared | Mandatory Verification & Regression Checks |
| :--- | :--- | :--- |
| **Phase 0 — Semantic Foundation** | **2-Way Reference Parity:**<br>1. Lean 4 `CRL.evalProgram` + `CRL.stepCostExpr` (`formal/lean/ChronologLedger/`)<br>2. Pure TS reference (`@chronolog-ledger/crl-ref`) | • Bit-identical Strict Ledger CBOR bytes, `txId`, outcome, statement fuel and rejection codes on all **11 golden vectors** ([Spec 06 §5](06-COMPOSITION-AND-MINIMAL-CORE.md)).<br>• **Mandatory negative vectors:** **two escrows, one payout → rejected (`escrow:restricted_shape_violation`, `GV-11`)**; **locked beneficiary output → rejected (`escrow:encumbered_payout_rejected`, `GV-12`)**; release at `effectiveTimeMs == deadlineMs` → rejected and refund at `deadlineMs - 1` without the seller → rejected (`GV-13`).<br>• Not yet covered: an NFT / `DelegateCap` profile-rejection vector; a boundary corpus for `U64`/`U256` overflow, `MulDivFloor` near `2^256 - 1`, and the static caps of §2.2 beyond what `wasm-parity` and `crl-arena` test. |
| **Phase 1 — Resource Prototype** | Lean 4 proofs (`FM-1`–`FM-4`) + resource kernel over the domain's final prefix | • `escrow_v1` Lean 4 theorems (`wellTypedAndBounded`, `noTypeErrAndCostSound`, `relationalEquivalence`, positive witnesses, `two_escrows_one_payout_rejected`, `locked_beneficiary_output_rejected`, `expired_release_rejected`) proved with zero `sorry`.<br>• Mutation suite: deleting `nowMs < datum.deadlineMs`, dropping the `inputs.len == 1` guard, allowing `OwnedByPredicate` payouts, or bypassing Stage 4 Conservation MUST each be killed by both the Lean theorem and runtime tests. |
| **Phase 2 — Mixed Workspace** | Chronolog page-log session + `collab` and `escrow` (both authored-order) | • Late offline edits in `collab` leave `domainStateRoot('escrow')` and `escrow_v1` unchanged (`FM-5`).<br>• A payout's effect release survives Chronolog checkpoint restore (`FM-6`).<br>• A host fault is thrown, never turned into a rejection. |
| **Phase 3 — Portable Verification (`CR-6`)** | **3-Way Differential Parity (`FM-7`):**<br>1. Lean 4 reference<br>2. TS reference<br>3. **`crl-interpreter.wasm`** on **Node 24**, **Chromium**, and **Cloudflare `workerd`**<br>+ **Extended `nanoda-lean4.wasm`** | • Bit-identical outcome across all golden vectors (on Node today) + ≥100,000 `fast-check` well-typed `CRL` programs & contexts (no fuzz suite yet).<br>• Strict `forbidFloats: true` validation rejects deliberate float-opcode / unreachable-float / float-conversion WASM mutants (`WasmModuleRejectedError('float_forbidden')`), omits float scratch locals, includes profile in cache key, and pins `WasmArtifactManifest` for `workerd`.<br>• Identical statement fuel and `vm:fuel_exhausted` cutoffs across Node, Chromium, and `workerd`.<br>• Extended `nanoda-lean4.wasm` accepts genuine `chronolog-proof-cert/v2` for `escrow_v1` in Mode 1 (`direct-nanoda`) and **deterministically rejects**: (a) `theorem release_safe : True := trivial` (wrong proposition!), (b) spoofed `CRL.evalProgram` with copied `semanticsHash` string, (c) mutated `programRef` AST, (d) forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`) or spoofed standard axiom types. |
| **Phase 4 — Settlement & Demo** | Fixed-committee (`n = 4, 7, 13`, `[4, 1, 1, 1]`) ML-DSA-65 settlement + Carol offline verification | • End-to-end Minimal Core Escrow Demo + `FM-8` fork non-redemption; Carol verifies offline via Option A (replay) or Option B (execution QC) across Node, Chromium, and `workerd`. |
| **Phase 5 — Proof Experiments (`CR-8`)** | Pluggable `ProofBackend` over bounded `CRL` transitions | • Measured prover/verifier latency & memory + independently reviewed QROM + BHT concrete security argument before authorizing value movement. |
