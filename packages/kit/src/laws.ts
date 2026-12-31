import { accountId, equalBytes, fixedBytes, fromHex, type First } from '@chronolog-ledger/core'

/**
 * Pure ledger-side law descriptors and Rattle ↔ Chronolog adapters (Spec 17, Spec 28 §4 & §13.9).
 *
 * Chronolog owns the canonical law hashing (`lawId`), authority rows (`shown`, `law_commit`, `law_show`, `law_convict`)
 * and WASI proof runner (`@chronolog/peer-session`, wrapped in `@chronolog-ledger/runtime`). This module provides
 * the dependency-free types and helpers shared by contracts, `reviewIntent`, and the approval window.
 */

const HEX64 = /^[0-9a-f]{64}$/u

/** Shape of `@chronolog/proof-checker`'s `LawSpec` (without coupling `@chronolog-ledger/kit` to the checker package). */
export interface RattleLawSpec {
  readonly checker: string
  readonly shell: string | null
  /** What is to be proved, with exactly one `{file}` gap for the program's bytes. */
  readonly statement: string
  readonly exit?: string | null
  readonly maxFuel?: string
  readonly maxMemoryBytes?: string
}

/** Chronolog's canonical `Law` descriptor (`@chronolog/peer-session` `Law`). */
export interface LawSpec {
  /** 32-byte hex hash of the law's checker. */
  readonly checker: string
  /** Statement template `[before, after]` with one gap for the program. */
  readonly asks: readonly [before: string, after: string]
  /** 32-byte hex hash of the owner's shell around the program, or `null`. */
  readonly shell: string | null
  /** `'answer'`: about one question/answer (provable or testable). `'whole'`: about more than one answer (provable only). */
  readonly of: 'answer' | 'whole'
}

/**
 * Human-readable description of one law, shown to people before they sign (`reviewIntent` & `packages/page/src/approval.ts`,
 * Spec 17 §4 & §13). Pinned by the wallet or approval window — never trusted from an untrusted page.
 */
export interface LawDescription {
  /** 32-byte canonical Chronolog `lawId` (bytes or 64-char hex). */
  readonly id: Uint8Array | string
  /** Short identifier (e.g. `'fund/price-bounds'`, `'pool/share-keeps'`). */
  readonly name: string
  /** One plain sentence for people (Spec 17 §4: "Each law has one sentence for people, shown before anybody puts something in"). */
  readonly sentence: string
  /** Whether the program is proved to keep the law or tested at each step (Spec 17 §13). */
  readonly mode: 'proved' | 'tested'
  readonly of?: 'answer' | 'whole'
}

/** Convert a Rattle `@chronolog/proof-checker` `LawSpec` into Chronolog's canonical `LawSpec` (`{ checker, asks, shell, of }`). */
export function rattleLawToSpec(spec: RattleLawSpec, of: 'answer' | 'whole' = 'answer'): LawSpec {
  if (!HEX64.test(spec.checker)) throw new RangeError(`LAW_INVALID: checker must be 64 lowercase hex characters, got ${spec.checker}`)
  if (spec.shell !== null && !HEX64.test(spec.shell)) throw new RangeError(`LAW_INVALID: shell must be null or 64 lowercase hex characters, got ${spec.shell}`)
  const parts = spec.statement.split('{file}')
  if (parts.length !== 2) throw new RangeError(`LAW_INVALID: statement must contain exactly one "{file}" placeholder (found ${parts.length - 1})`)
  return { checker: spec.checker, asks: [parts[0]!, parts[1]!], shell: spec.shell, of }
}

/** Normalize a 32-byte law id (`Uint8Array` or 64-hex string) to 32 bytes. */
export function lawBytes(id: Uint8Array | string): Uint8Array {
  if (typeof id === 'string') {
    if (!HEX64.test(id)) throw new RangeError(`LAW_ID_INVALID: expected 64 lowercase hex characters`)
    return fromHex(id)
  }
  return fixedBytes(id)
}

/**
 * Verifies the `id → First → program → law` chain of Spec 28 §13.9:
 * 1. Confirms `accountId(first) === at` (the account's id commits cryptographically to `first.program` and `first.input`).
 * 2. Checks whether `first.program` is shown to keep `law` via the caller's `isShown` predicate (e.g. `ledger.isLawShown`).
 * Throws if `first` does not match `at`.
 */
export function accountHasLaw(
  at: Uint8Array,
  first: First,
  law: Uint8Array | string,
  isShown: (program: Uint8Array, law: Uint8Array) => boolean,
): { readonly program: Uint8Array; readonly law: Uint8Array; readonly kept: boolean } {
  const expected = accountId(first)
  if (!equalBytes(expected, fixedBytes(at))) {
    throw new Error('ACCOUNT_FIRST_MISMATCH: First does not hash to this account id')
  }
  const lawIdBytes = lawBytes(law)
  return { program: first.program, law: lawIdBytes, kept: isShown(first.program, lawIdBytes) }
}
