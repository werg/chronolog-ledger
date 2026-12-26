import {
  codec, compareBytes, equalBytes, fixedBytes, prefixedHash, sha256, toHex, utf8,
} from '@chronolog-ledger/core'
import { CheckerKernel, STANDARD_LEAN_AXIOMS } from './trust-receipt.js'

/**
 * Decentralized Verified Registries & S4 Release Manifests (Spec 19 §7–§8, Spec 21 §3).
 *
 * Forkable, log-reducible on-log registries indexing contracts, laws, alternative UIs/skins,
 * signed Library Packs (with 3-browser hostile test attestations), and `/pkg/*` Wasm tools,
 * plus strict S4 release-manifest verification forbidding extraneous or host-mutated HTML/JS.
 */

export const REGISTRY_ENTRY_TAG = 'chronolog-ledger/registry-entry/v1'
export const RELEASE_MANIFEST_TAG = 'chronolog-ledger/release-manifest/v1'
export const THEOREM_SIG_TAG = 'chronolog-ledger/theorem-sig/v1'

export const MultiCheckerVerdict = codec.record({
  checker: CheckerKernel,
  checkerModuleRef: codec.id,
  verdict: codec.oneOf('passed', 'refused'),
  theoremSignatures: codec.list(codec.id),
  axioms: codec.list(codec.str),
  proofRef: codec.id,
  marks: codec.nullable(codec.id),
})
export type MultiCheckerVerdict = codec.Of<typeof MultiCheckerVerdict>

export const BrowserEngine = codec.oneOf('chromium', 'firefox', 'webkit')
export type BrowserEngine = codec.Of<typeof BrowserEngine>

export const ALL_BROWSER_ENGINES: readonly BrowserEngine[] = ['chromium', 'firefox', 'webkit']

export const BrowserHostileTestAttestation = codec.record({
  engine: BrowserEngine,
  engineVersion: codec.str,
  suiteRef: codec.id,
  passed: codec.flag,
  casesPassed: codec.u32,
  attestationRef: codec.id,
})
export type BrowserHostileTestAttestation = codec.Of<typeof BrowserHostileTestAttestation>

export const ReleaseFileEntry = codec.record({
  path: codec.str,
  sha256: codec.id,
  size: codec.u64,
  contentType: codec.str,
})
export type ReleaseFileEntry = codec.Of<typeof ReleaseFileEntry>

export const ReleaseManifest = codec.record({
  derivationRef: codec.id,
  sourceVfsRoot: codec.id,
  rulesRef: codec.nullable(codec.id),
  libraryPackRef: codec.nullable(codec.id),
  hostConfigPath: codec.nullable(codec.str),
  files: codec.list(ReleaseFileEntry),
})
export type ReleaseManifest = codec.Of<typeof ReleaseManifest>

const COMMON_REGISTRY_FIELDS = {
  name: codec.str,
  version: codec.str,
  publisher: codec.id,
  artifactRef: codec.id,
  derivationRef: codec.nullable(codec.id),
  verdicts: codec.list(MultiCheckerVerdict),
  receiptId: codec.nullable(codec.id),
} as const

export const RegistryEntry = codec.choice({
  contract: {
    ...COMMON_REGISTRY_FIELDS,
    lawsRef: codec.nullable(codec.id),
    theoremSignatures: codec.list(codec.id),
    meansRef: codec.nullable(codec.id),
  },
  law: {
    ...COMMON_REGISTRY_FIELDS,
    lawsSpecRef: codec.id,
    exitRef: codec.nullable(codec.id),
    theoremSignatures: codec.list(codec.id),
    checkerModuleRefs: codec.list(codec.id),
  },
  ui: {
    ...COMMON_REGISTRY_FIELDS,
    targetRulesRef: codec.id,
    libraryPackRef: codec.id,
    releaseManifestRef: codec.id,
    theoremSignatures: codec.list(codec.id),
    tier: codec.oneOf('tier-1', 'tier-2', 'tier-3'),
  },
  'library-pack': {
    ...COMMON_REGISTRY_FIELDS,
    dtsTableRef: codec.id,
    elementCount: codec.u32,
    browserAttestations: codec.list(BrowserHostileTestAttestation),
  },
  'tool-pkg': {
    ...COMMON_REGISTRY_FIELDS,
    pkgPath: codec.str,
    runtime: codec.oneOf('wasi-proc-v3', 'wasi-cas-v1'),
    libRootRef: codec.nullable(codec.id),
  },
})
export type RegistryEntry = codec.Of<typeof RegistryEntry>
export type RegistryEntryKind = RegistryEntry['kind']

export const RegistryLogEvent = codec.choice({
  publish: {
    entry: RegistryEntry,
  },
  addVerdict: {
    entryId: codec.id,
    verdict: MultiCheckerVerdict,
  },
  revoke: {
    entryId: codec.id,
    reason: codec.str,
  },
})
export type RegistryLogEvent = codec.Of<typeof RegistryLogEvent>

/** Deterministic 32-byte index key for a theorem or law signature string. */
export const theoremSignatureHash = (signature: string): Uint8Array =>
  prefixedHash(THEOREM_SIG_TAG, utf8(signature))

export const registryEntryId = (entry: RegistryEntry): Uint8Array =>
  prefixedHash(REGISTRY_ENTRY_TAG, RegistryEntry.encode(entry))

export const releaseManifestId = (manifest: ReleaseManifest): Uint8Array =>
  prefixedHash(RELEASE_MANIFEST_TAG, ReleaseManifest.encode(manifest))

export interface RegistryVerificationPolicy {
  /** Checkers that must all have a passing verdict on the entry (e.g. `['lean', 'nanoda']` or `['rattle']`). */
  readonly requiredCheckers?: readonly CheckerKernel[]
  /** Permitted axioms for Lean / Nanoda verdicts. Default: `['Classical.choice', 'Quot.sound', 'propext']`. */
  readonly allowedLeanAxioms?: readonly string[]
  /** Optional pinned checker module hashes per checker kernel. */
  readonly pinnedCheckers?: Readonly<Partial<Record<CheckerKernel, Uint8Array>>>
  /** For `'library-pack'` entries, require passing hostile-test attestations on Chromium, Firefox, and WebKit. */
  readonly requireAllThreeBrowsers?: boolean
  /** Require `entry.derivationRef !== null`. */
  readonly requireDerivation?: boolean
  /** Reject entries carrying any `'refused'` verdict from a checker. Default: `true`. */
  readonly rejectRefused?: boolean
}

export interface RegistryQuery {
  readonly kind?: RegistryEntryKind
  readonly theoremSignature?: Uint8Array
  readonly targetRulesRef?: Uint8Array
  readonly libraryPackRef?: Uint8Array
  readonly pkgPath?: string
  readonly includeRevoked?: boolean
  readonly policy?: RegistryVerificationPolicy
}

export interface RegistryRecord {
  readonly entryId: Uint8Array
  readonly entry: RegistryEntry
  readonly verdicts: readonly MultiCheckerVerdict[]
  readonly revoked: boolean
  readonly revokeReason: string | null
}

function entryTheoremSignatures(entry: RegistryEntry): readonly Uint8Array[] {
  if (entry.kind === 'contract' || entry.kind === 'law' || entry.kind === 'ui') {
    return entry.theoremSignatures
  }
  return []
}

function verdictSatisfiesPolicy(
  verdict: MultiCheckerVerdict,
  allowedLeanAxioms: ReadonlySet<string>,
  pinnedCheckers: Readonly<Partial<Record<CheckerKernel, Uint8Array>>> | undefined,
): boolean {
  if (verdict.verdict !== 'passed') return false
  const pinned = pinnedCheckers?.[verdict.checker]
  if (pinned && !equalBytes(verdict.checkerModuleRef, pinned)) return false
  if (verdict.checker === 'lean' || verdict.checker === 'nanoda') {
    for (const ax of verdict.axioms) {
      if (!allowedLeanAxioms.has(ax)) return false
    }
  }
  return true
}

function recordSatisfiesPolicy(record: RegistryRecord, policy: RegistryVerificationPolicy): boolean {
  if (policy.requireDerivation && record.entry.derivationRef === null) return false

  const rejectRefused = policy.rejectRefused ?? true
  if (rejectRefused) {
    for (const v of record.verdicts) {
      if (v.verdict === 'refused') {
        const pinned = policy.pinnedCheckers?.[v.checker]
        if (!pinned || equalBytes(v.checkerModuleRef, pinned)) return false
      }
    }
  }

  const allowedLeanAxioms = new Set(policy.allowedLeanAxioms ?? STANDARD_LEAN_AXIOMS)
  if (policy.requiredCheckers && policy.requiredCheckers.length > 0) {
    for (const req of policy.requiredCheckers) {
      const ok = record.verdicts.some(
        v => v.checker === req && verdictSatisfiesPolicy(v, allowedLeanAxioms, policy.pinnedCheckers),
      )
      if (!ok) return false
    }
  } else {
    // Even without explicit requiredCheckers, any Lean/Nanoda passing verdict relied on must not break custom axiom pins
    // if `allowedLeanAxioms` was explicitly supplied.
    if (policy.allowedLeanAxioms !== undefined) {
      for (const v of record.verdicts) {
        if (v.verdict === 'passed' && (v.checker === 'lean' || v.checker === 'nanoda')) {
          if (v.axioms.some(ax => !allowedLeanAxioms.has(ax))) return false
        }
      }
    }
  }

  if (policy.requireAllThreeBrowsers && record.entry.kind === 'library-pack') {
    for (const engine of ALL_BROWSER_ENGINES) {
      const ok = record.entry.browserAttestations.some(
        a => a.engine === engine && a.passed && a.casesPassed > 0,
      )
      if (!ok) return false
    }
  }

  return true
}

/**
 * In-memory and log-reducible decentralized registry index.
 * Supports forkable local state, third-party verdict attachment, revocation,
 * and policy-enforced queries.
 */
export class VerifiedRegistry {
  private readonly records = new Map<
    string,
    {
      readonly entryId: Uint8Array
      readonly entry: RegistryEntry
      readonly verdicts: MultiCheckerVerdict[]
      revoked: boolean
      revokeReason: string | null
    }
  >()

  /** Reduce a sequence of on-log `RegistryLogEvent`s into a new `VerifiedRegistry`. */
  static fromEvents(events: readonly RegistryLogEvent[]): VerifiedRegistry {
    const reg = new VerifiedRegistry()
    for (const ev of events) reg.applyEvent(ev)
    return reg
  }

  /** Publish a canonical `RegistryEntry` (validates strict CBOR encoding). */
  publish(entry: RegistryEntry): Uint8Array {
    // Validate canonical encoding and kind-specific structural invariants.
    if (entry.kind === 'tool-pkg' && !entry.pkgPath.startsWith('/pkg/')) {
      throw new TypeError(`registry: tool-pkg path must start with "/pkg/", got "${entry.pkgPath}"`)
    }
    const bytes = RegistryEntry.encode(entry)
    const canonical = RegistryEntry.decode(bytes)
    const id = prefixedHash(REGISTRY_ENTRY_TAG, bytes)
    const hex = toHex(id)
    if (!this.records.has(hex)) {
      this.records.set(hex, {
        entryId: id,
        entry: canonical,
        verdicts: [...canonical.verdicts],
        revoked: false,
        revokeReason: null,
      })
    }
    return id
  }

  /** Attach an independent checker verdict to an existing published entry. */
  addVerdict(entryId: Uint8Array, verdict: MultiCheckerVerdict): void {
    const hex = toHex(fixedBytes(entryId, 32))
    const rec = this.records.get(hex)
    if (!rec) throw new TypeError(`registry: unknown entry ${hex}`)
    const encoded = MultiCheckerVerdict.encode(verdict)
    const duplicate = rec.verdicts.some(existing => equalBytes(MultiCheckerVerdict.encode(existing), encoded))
    if (!duplicate) {
      rec.verdicts.push(MultiCheckerVerdict.decode(encoded))
    }
  }

  /** Mark an entry revoked with a reason. */
  revoke(entryId: Uint8Array, reason: string): void {
    const hex = toHex(fixedBytes(entryId, 32))
    const rec = this.records.get(hex)
    if (!rec) throw new TypeError(`registry: unknown entry ${hex}`)
    rec.revoked = true
    rec.revokeReason = reason
  }

  /** Apply one log event (`publish` | `addVerdict` | `revoke`). */
  applyEvent(event: RegistryLogEvent): void {
    switch (event.kind) {
      case 'publish':
        this.publish(event.entry)
        return
      case 'addVerdict':
        this.addVerdict(event.entryId, event.verdict)
        return
      case 'revoke':
        this.revoke(event.entryId, event.reason)
        return
    }
  }

  /** Create an independent fork of this registry's current state. */
  fork(): VerifiedRegistry {
    const copy = new VerifiedRegistry()
    for (const [hex, rec] of this.records.entries()) {
      copy.records.set(hex, {
        entryId: rec.entryId,
        entry: rec.entry,
        verdicts: [...rec.verdicts],
        revoked: rec.revoked,
        revokeReason: rec.revokeReason,
      })
    }
    return copy
  }

  get(entryId: Uint8Array): RegistryRecord | null {
    const rec = this.records.get(toHex(fixedBytes(entryId, 32)))
    if (!rec) return null
    return {
      entryId: rec.entryId,
      entry: rec.entry,
      verdicts: [...rec.verdicts],
      revoked: rec.revoked,
      revokeReason: rec.revokeReason,
    }
  }

  get size(): number {
    return this.records.size
  }

  /** Query entries by kind, theorem signature, target rules, library pack, tool path, and verification policy. */
  query(filter: RegistryQuery = {}): readonly RegistryRecord[] {
    const theoremSig = filter.theoremSignature ? fixedBytes(filter.theoremSignature, 32) : null
    const targetRules = filter.targetRulesRef ? fixedBytes(filter.targetRulesRef, 32) : null
    const libPack = filter.libraryPackRef ? fixedBytes(filter.libraryPackRef, 32) : null
    const out: RegistryRecord[] = []

    for (const rec of this.records.values()) {
      if (!filter.includeRevoked && rec.revoked) continue
      if (filter.kind && rec.entry.kind !== filter.kind) continue
      if (theoremSig) {
        const sigs = entryTheoremSignatures(rec.entry)
        const inEntry = sigs.some(s => equalBytes(s, theoremSig))
        const inVerdict = rec.verdicts.some(
          v => v.verdict === 'passed' && v.theoremSignatures.some(s => equalBytes(s, theoremSig)),
        )
        if (!inEntry && !inVerdict) continue
      }
      if (targetRules) {
        if (rec.entry.kind !== 'ui' || !equalBytes(rec.entry.targetRulesRef, targetRules)) continue
      }
      if (libPack) {
        if (rec.entry.kind !== 'ui' || !equalBytes(rec.entry.libraryPackRef, libPack)) continue
      }
      if (filter.pkgPath !== undefined) {
        if (rec.entry.kind !== 'tool-pkg' || rec.entry.pkgPath !== filter.pkgPath) continue
      }
      const snapshot: RegistryRecord = {
        entryId: rec.entryId,
        entry: rec.entry,
        verdicts: [...rec.verdicts],
        revoked: rec.revoked,
        revokeReason: rec.revokeReason,
      }
      if (filter.policy && !recordSatisfiesPolicy(snapshot, filter.policy)) continue
      out.push(snapshot)
    }

    out.sort((a, b) => compareBytes(a.entryId, b.entryId))
    return out
  }
}

export type ReleaseVerificationErrorCode =
  | 'EMPTY_MANIFEST'
  | 'INVALID_PATH'
  | 'UNSORTED_OR_DUPLICATE_PATHS'
  | 'INVALID_HOST_CONFIG_PATH'
  | 'DERIVATION_MISMATCH'
  | 'SOURCE_ROOT_MISMATCH'
  | 'RULES_MISMATCH'
  | 'LIBRARY_PACK_MISMATCH'
  | 'MISSING_FILE'
  | 'SIZE_MISMATCH'
  | 'HASH_MISMATCH'
  | 'HOST_MUTATED_ASSET'
  | 'EXTRANEOUS_FILE'
  | 'EXTRANEOUS_EXECUTABLE_FILE'

export interface ReleaseVerificationError {
  readonly code: ReleaseVerificationErrorCode
  readonly path?: string
  readonly message: string
}

export type ReleaseVerificationResult =
  | { readonly ok: true; readonly manifestId: Uint8Array; readonly fileCount: number }
  | { readonly ok: false; readonly errors: readonly ReleaseVerificationError[] }

export interface ReleaseManifestOptions {
  readonly expectedDerivationRef?: Uint8Array
  readonly expectedSourceVfsRoot?: Uint8Array
  readonly expectedRulesRef?: Uint8Array
  readonly expectedLibraryPackRef?: Uint8Array
}

const EXECUTABLE_WEB_EXTENSIONS = ['.html', '.htm', '.js', '.mjs', '.cjs', '.wasm', '.svg'] as const

function isSafeRelativePath(path: string): boolean {
  if (path.length === 0 || path.startsWith('/') || path.endsWith('/') || path.includes('\\') || path.includes('\0')) {
    return false
  }
  const parts = path.split('/')
  return parts.every(seg => seg.length > 0 && seg !== '.' && seg !== '..')
}

function isExecutableWebAsset(path: string, contentType?: string): boolean {
  const lower = path.toLowerCase()
  if (EXECUTABLE_WEB_EXTENSIONS.some(ext => lower.endsWith(ext))) return true
  if (contentType) {
    const ct = contentType.toLowerCase()
    if (ct.includes('html') || ct.includes('javascript') || ct.includes('wasm') || ct.includes('svg')) {
      return true
    }
  }
  return false
}

/**
 * Verify an S4 `ReleaseManifest` against actual delivered file bytes.
 * Checks exact file hashes and sizes, forbids extraneous or host-mutated HTML/JS/Wasm files,
 * and verifies derivation, source root, rules, and library pack linkage.
 */
export function verifyReleaseManifest(
  manifest: ReleaseManifest,
  actualFiles: ReadonlyMap<string, Uint8Array> | Readonly<Record<string, Uint8Array>>,
  options: ReleaseManifestOptions = {},
): ReleaseVerificationResult {
  const errors: ReleaseVerificationError[] = []

  if (manifest.files.length === 0) {
    errors.push({ code: 'EMPTY_MANIFEST', message: 'release manifest declares zero files' })
  }

  // Validate canonical ordering, uniqueness, and safe relative paths.
  const manifestPaths = new Set<string>()
  let prevPath: string | null = null
  for (const file of manifest.files) {
    if (!isSafeRelativePath(file.path)) {
      errors.push({ code: 'INVALID_PATH', path: file.path, message: `unsafe release file path "${file.path}"` })
    }
    if (prevPath !== null && file.path <= prevPath) {
      errors.push({
        code: 'UNSORTED_OR_DUPLICATE_PATHS',
        path: file.path,
        message: `manifest files must be strictly sorted with unique paths (at "${file.path}")`,
      })
    }
    prevPath = file.path
    manifestPaths.add(file.path)
  }

  // Validate optional isolated hostConfigPath: must be inert data and never overlap manifest files.
  if (manifest.hostConfigPath !== null) {
    const hcp = manifest.hostConfigPath
    if (!isSafeRelativePath(hcp) || isExecutableWebAsset(hcp) || manifestPaths.has(hcp)) {
      errors.push({
        code: 'INVALID_HOST_CONFIG_PATH',
        path: hcp,
        message: `hostConfigPath "${hcp}" must be a safe, non-executable path distinct from manifest files`,
      })
    }
  }

  // Check optional derivation / source / rules / library-pack pins.
  if (options.expectedDerivationRef && !equalBytes(manifest.derivationRef, fixedBytes(options.expectedDerivationRef, 32))) {
    errors.push({
      code: 'DERIVATION_MISMATCH',
      message: `manifest derivationRef ${toHex(manifest.derivationRef)} does not match expected ${toHex(options.expectedDerivationRef)}`,
    })
  }
  if (options.expectedSourceVfsRoot && !equalBytes(manifest.sourceVfsRoot, fixedBytes(options.expectedSourceVfsRoot, 32))) {
    errors.push({
      code: 'SOURCE_ROOT_MISMATCH',
      message: `manifest sourceVfsRoot ${toHex(manifest.sourceVfsRoot)} does not match expected ${toHex(options.expectedSourceVfsRoot)}`,
    })
  }
  if (options.expectedRulesRef) {
    const expected = fixedBytes(options.expectedRulesRef, 32)
    if (!manifest.rulesRef || !equalBytes(manifest.rulesRef, expected)) {
      errors.push({
        code: 'RULES_MISMATCH',
        message: `manifest rulesRef does not match expected ${toHex(expected)}`,
      })
    }
  }
  if (options.expectedLibraryPackRef) {
    const expected = fixedBytes(options.expectedLibraryPackRef, 32)
    if (!manifest.libraryPackRef || !equalBytes(manifest.libraryPackRef, expected)) {
      errors.push({
        code: 'LIBRARY_PACK_MISMATCH',
        message: `manifest libraryPackRef does not match expected ${toHex(expected)}`,
      })
    }
  }

  const actualMap: ReadonlyMap<string, Uint8Array> =
    actualFiles instanceof Map
      ? actualFiles
      : new Map(Object.entries(actualFiles as Readonly<Record<string, Uint8Array>>))

  // Verify every declared file is present with exact size and SHA-256.
  for (const file of manifest.files) {
    const bytes = actualMap.get(file.path)
    if (!bytes) {
      errors.push({ code: 'MISSING_FILE', path: file.path, message: `missing manifest file "${file.path}"` })
      continue
    }
    const executable = isExecutableWebAsset(file.path, file.contentType)
    const actualHash = sha256(bytes)
    const sizeMatches = BigInt(bytes.length) === file.size
    const hashMatches = equalBytes(actualHash, file.sha256)
    if (!hashMatches) {
      errors.push({
        code: executable ? 'HOST_MUTATED_ASSET' : 'HASH_MISMATCH',
        path: file.path,
        message: executable
          ? `executable asset "${file.path}" was mutated (expected ${toHex(file.sha256)}, got ${toHex(actualHash)})`
          : `hash mismatch for "${file.path}" (expected ${toHex(file.sha256)}, got ${toHex(actualHash)})`,
      })
    } else if (!sizeMatches) {
      errors.push({
        code: 'SIZE_MISMATCH',
        path: file.path,
        message: `size mismatch for "${file.path}" (expected ${file.size}, got ${bytes.length})`,
      })
    }
  }

  // Forbid extraneous files (except a valid, inert hostConfigPath).
  for (const path of actualMap.keys()) {
    if (manifestPaths.has(path)) continue
    if (manifest.hostConfigPath !== null && path === manifest.hostConfigPath && !isExecutableWebAsset(path)) {
      continue
    }
    const executable = isExecutableWebAsset(path)
    errors.push({
      code: executable ? 'EXTRANEOUS_EXECUTABLE_FILE' : 'EXTRANEOUS_FILE',
      path,
      message: executable
        ? `extraneous executable file "${path}" not declared in release manifest`
        : `extraneous file "${path}" not declared in release manifest`,
    })
  }

  if (errors.length > 0) {
    return { ok: false, errors }
  }
  return {
    ok: true,
    manifestId: releaseManifestId(manifest),
    fileCount: manifest.files.length,
  }
}
