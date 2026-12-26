import {
  codec, equalBytes, fixedBytes, prefixedHash, toHex,
} from '@chronolog-ledger/core'
import { type ReleaseManifest, releaseManifestId } from './registry.js'

/**
 * On-Log Derivation Workbench Builder & Provenance Verifier (Spec 18 S4/S5, Spec 21 §2).
 *
 * Canonical CBOR codecs and deterministic builders for `wasi-proc-v3` on-log build and
 * proof-checking derivations, plus end-to-end S4/S5 verification from `chronolog/vfs`
 * source root through build and proof derivations to a deployed `ReleaseManifest`.
 */

export const WORKBENCH_DRV_TAG = 'chronolog-ledger/workbench-drv/v1'

export const WorkbenchJob = codec.oneOf(
  'build-wasm',
  'check-lean',
  'check-nanoda',
  'check-rattle',
  'prove-wasi',
)
export type WorkbenchJob = codec.Of<typeof WorkbenchJob>

export const PROOF_WORKBENCH_JOBS: readonly WorkbenchJob[] = [
  'check-lean',
  'check-nanoda',
  'check-rattle',
  'prove-wasi',
]

export const PinnedTool = codec.record({
  name: codec.str,
  pkgPath: codec.str,
  packageRef: codec.id,
  version: codec.str,
})
export type PinnedTool = codec.Of<typeof PinnedTool>

export const DerivationInput = codec.record({
  name: codec.str,
  ref: codec.id,
})
export type DerivationInput = codec.Of<typeof DerivationInput>

export const WorkbenchDerivation = codec.record({
  profile: codec.oneOf('wasi-proc-v3', 'wasi-cas-v1'),
  job: WorkbenchJob,
  sourceVfsRoot: codec.id,
  tools: codec.list(PinnedTool),
  inputs: codec.list(DerivationInput),
  entrypoint: codec.str,
  params: codec.asRecordOf(codec.str),
  maxFuel: codec.u64,
  maxMemoryBytes: codec.u64,
  expectedOutputRef: codec.nullable(codec.id),
})
export type WorkbenchDerivation = codec.Of<typeof WorkbenchDerivation>

/** Deterministic S5 execution claim for a completed `WorkbenchDerivation`. */
export const WorkbenchOutputClaim = codec.record({
  derivationRef: codec.id,
  outputRef: codec.id,
  readSetPure: codec.flag,
  fuelUsed: codec.u64,
  memoryUsedBytes: codec.u64,
  exitCode: codec.u32,
})
export type WorkbenchOutputClaim = codec.Of<typeof WorkbenchOutputClaim>

export const workbenchDerivationId = (derivation: WorkbenchDerivation): Uint8Array =>
  prefixedHash(WORKBENCH_DRV_TAG, WorkbenchDerivation.encode(derivation))

export interface CreateWorkbenchDerivationSpec {
  readonly profile?: 'wasi-proc-v3' | 'wasi-cas-v1'
  readonly job: WorkbenchJob
  readonly sourceVfsRoot: Uint8Array
  readonly tools: readonly PinnedTool[]
  readonly inputs?: readonly DerivationInput[]
  readonly entrypoint: string
  readonly params?: Readonly<Record<string, string>>
  readonly maxFuel: bigint
  readonly maxMemoryBytes: bigint
  readonly expectedOutputRef?: Uint8Array | null
}

/**
 * Deterministically build and canonically normalize a `WorkbenchDerivation`.
 * Sorts tools by `pkgPath`, inputs by `name`, and params by key so identical logical
 * derivations always hash to the exact same `workbenchDerivationId`.
 */
export function createWorkbenchDerivation(spec: CreateWorkbenchDerivationSpec): WorkbenchDerivation {
  const sourceVfsRoot = fixedBytes(spec.sourceVfsRoot, 32)
  if (spec.entrypoint.trim().length === 0) {
    throw new TypeError('workbench: entrypoint must be non-empty')
  }
  if (spec.maxFuel <= 0n) {
    throw new RangeError('workbench: maxFuel must be positive')
  }
  if (spec.maxMemoryBytes <= 0n) {
    throw new RangeError('workbench: maxMemoryBytes must be positive')
  }
  if (spec.tools.length === 0) {
    throw new TypeError('workbench: at least one pinned /pkg tool is required')
  }

  const seenToolPaths = new Set<string>()
  const seenToolNames = new Set<string>()
  const tools = spec.tools.map(t => {
    if (!t.pkgPath.startsWith('/pkg/') || t.pkgPath.length <= '/pkg/'.length || t.pkgPath.includes('..')) {
      throw new TypeError(`workbench: invalid tool pkgPath "${t.pkgPath}"`)
    }
    if (seenToolPaths.has(t.pkgPath)) {
      throw new TypeError(`workbench: duplicate tool pkgPath "${t.pkgPath}"`)
    }
    if (seenToolNames.has(t.name)) {
      throw new TypeError(`workbench: duplicate tool name "${t.name}"`)
    }
    seenToolPaths.add(t.pkgPath)
    seenToolNames.add(t.name)
    return {
      name: t.name,
      pkgPath: t.pkgPath,
      packageRef: fixedBytes(t.packageRef, 32),
      version: t.version,
    }
  })
  tools.sort((a, b) => (a.pkgPath < b.pkgPath ? -1 : a.pkgPath > b.pkgPath ? 1 : 0))

  const seenInputs = new Set<string>()
  const inputs = (spec.inputs ?? []).map(inp => {
    if (inp.name.trim().length === 0) {
      throw new TypeError('workbench: derivation input name must be non-empty')
    }
    if (seenInputs.has(inp.name)) {
      throw new TypeError(`workbench: duplicate derivation input "${inp.name}"`)
    }
    seenInputs.add(inp.name)
    return { name: inp.name, ref: fixedBytes(inp.ref, 32) }
  })
  inputs.sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0))

  const paramEntries = Object.entries(spec.params ?? {}).sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0))
  const params = Object.fromEntries(paramEntries)

  const expectedOutputRef = spec.expectedOutputRef ? fixedBytes(spec.expectedOutputRef, 32) : null

  return {
    profile: spec.profile ?? 'wasi-proc-v3',
    job: spec.job,
    sourceVfsRoot,
    tools,
    inputs,
    entrypoint: spec.entrypoint,
    params,
    maxFuel: spec.maxFuel,
    maxMemoryBytes: spec.maxMemoryBytes,
    expectedOutputRef,
  }
}

export type DerivationChainErrorCode =
  | 'INVALID_JOB_KIND'
  | 'INVALID_BOUNDS'
  | 'INVALID_TOOL'
  | 'UNPINNED_TOOL'
  | 'SOURCE_ROOT_MISMATCH'
  | 'EXPECTED_OUTPUT_MISMATCH'
  | 'PROOF_NOT_BOUND_TO_BUILD'
  | 'CLAIM_MISMATCH'
  | 'CLAIM_FAILED'
  | 'CLAIM_EXCEEDED_LIMITS'
  | 'MANIFEST_SOURCE_MISMATCH'
  | 'MANIFEST_DERIVATION_MISMATCH'
  | 'MANIFEST_MISSING_BUILD_ARTIFACT'

export interface DerivationChainError {
  readonly code: DerivationChainErrorCode
  readonly stage: 'build' | 'proof' | 'release'
  readonly message: string
}

export type DerivationChainResult =
  | {
      readonly ok: true
      readonly sourceVfsRoot: Uint8Array
      readonly buildDerivationId: Uint8Array
      readonly proofDerivationId: Uint8Array
      readonly releaseManifestId: Uint8Array
    }
  | {
      readonly ok: false
      readonly errors: readonly DerivationChainError[]
    }

export interface VerifyDerivationChainOptions {
  /** Require the release manifest to include `buildOutputRef` at this specific path. */
  readonly expectedBuildArtifactPath?: string
  /** Restrict allowed proof job kinds (e.g. `['check-rattle']` or `['check-lean', 'check-nanoda']`). */
  readonly allowedProofJobs?: readonly WorkbenchJob[]
  /** Optional S5 output claim for the build derivation. */
  readonly buildClaim?: WorkbenchOutputClaim
  /** Optional S5 output claim for the proof derivation. */
  readonly proofClaim?: WorkbenchOutputClaim
  /** Optional pinned `/pkg/*` tool hashes (`pkgPath -> expected packageRef`). */
  readonly pinnedTools?: Readonly<Record<string, Uint8Array>>
}

function validateJobToolsAndBounds(
  job: WorkbenchDerivation,
  stage: 'build' | 'proof',
  pinnedTools: Readonly<Record<string, Uint8Array>> | undefined,
  errors: DerivationChainError[],
): void {
  if (job.maxFuel <= 0n || job.maxMemoryBytes <= 0n) {
    errors.push({ code: 'INVALID_BOUNDS', stage, message: `${stage} job must declare positive maxFuel and maxMemoryBytes` })
  }
  if (job.tools.length === 0) {
    errors.push({ code: 'INVALID_TOOL', stage, message: `${stage} job declares no pinned /pkg tools` })
  }
  for (const tool of job.tools) {
    if (!tool.pkgPath.startsWith('/pkg/') || tool.pkgPath.includes('..')) {
      errors.push({ code: 'INVALID_TOOL', stage, message: `${stage} tool has invalid pkgPath "${tool.pkgPath}"` })
    }
    const pinned = pinnedTools?.[tool.pkgPath]
    if (pinned && !equalBytes(tool.packageRef, fixedBytes(pinned, 32))) {
      errors.push({
        code: 'UNPINNED_TOOL',
        stage,
        message: `${stage} tool "${tool.pkgPath}" uses ${toHex(tool.packageRef)}, expected pinned ${toHex(pinned)}`,
      })
    }
  }
}

function validateClaim(
  claim: WorkbenchOutputClaim,
  job: WorkbenchDerivation,
  derivationId: Uint8Array,
  expectedOutput: Uint8Array,
  stage: 'build' | 'proof',
  errors: DerivationChainError[],
): void {
  if (!equalBytes(claim.derivationRef, derivationId)) {
    errors.push({
      code: 'CLAIM_MISMATCH',
      stage,
      message: `${stage} claim derivationRef ${toHex(claim.derivationRef)} does not match ${toHex(derivationId)}`,
    })
  }
  if (!equalBytes(claim.outputRef, expectedOutput)) {
    errors.push({
      code: 'CLAIM_MISMATCH',
      stage,
      message: `${stage} claim outputRef ${toHex(claim.outputRef)} does not match ${toHex(expectedOutput)}`,
    })
  }
  if (claim.exitCode !== 0) {
    errors.push({
      code: 'CLAIM_FAILED',
      stage,
      message: `${stage} claim exited with non-zero code ${claim.exitCode}`,
    })
  }
  if (claim.fuelUsed > job.maxFuel || claim.memoryUsedBytes > job.maxMemoryBytes) {
    errors.push({
      code: 'CLAIM_EXCEEDED_LIMITS',
      stage,
      message: `${stage} claim exceeded derivation resource limits`,
    })
  }
}

/**
 * Verify end-to-end S4/S5 provenance from `chronolog/vfs` source root through build
 * derivation, proof derivation, and deployed `ReleaseManifest`.
 */
export function verifyDerivationChain(
  sourceRoot: Uint8Array,
  buildJob: WorkbenchDerivation,
  buildOutputRef: Uint8Array,
  proofJob: WorkbenchDerivation,
  proofOutputRef: Uint8Array,
  releaseManifest: ReleaseManifest,
  options: VerifyDerivationChainOptions = {},
): DerivationChainResult {
  const root = fixedBytes(sourceRoot, 32)
  const buildOut = fixedBytes(buildOutputRef, 32)
  const proofOut = fixedBytes(proofOutputRef, 32)
  const errors: DerivationChainError[] = []

  // 1. Validate build derivation.
  if (buildJob.job !== 'build-wasm') {
    errors.push({
      code: 'INVALID_JOB_KIND',
      stage: 'build',
      message: `expected build job kind "build-wasm", got "${buildJob.job}"`,
    })
  }
  validateJobToolsAndBounds(buildJob, 'build', options.pinnedTools, errors)
  if (!equalBytes(buildJob.sourceVfsRoot, root)) {
    errors.push({
      code: 'SOURCE_ROOT_MISMATCH',
      stage: 'build',
      message: `buildJob sourceVfsRoot ${toHex(buildJob.sourceVfsRoot)} does not match ${toHex(root)}`,
    })
  }
  if (buildJob.expectedOutputRef !== null && !equalBytes(buildJob.expectedOutputRef, buildOut)) {
    errors.push({
      code: 'EXPECTED_OUTPUT_MISMATCH',
      stage: 'build',
      message: `buildJob expectedOutputRef ${toHex(buildJob.expectedOutputRef)} does not match buildOutputRef ${toHex(buildOut)}`,
    })
  }
  const buildDerivationId = workbenchDerivationId(buildJob)
  if (options.buildClaim) {
    validateClaim(options.buildClaim, buildJob, buildDerivationId, buildOut, 'build', errors)
  }

  // 2. Validate proof derivation and its binding to source + build output.
  const allowedProofJobs = options.allowedProofJobs ?? PROOF_WORKBENCH_JOBS
  if (!PROOF_WORKBENCH_JOBS.includes(proofJob.job) || !allowedProofJobs.includes(proofJob.job)) {
    errors.push({
      code: 'INVALID_JOB_KIND',
      stage: 'proof',
      message: `proof job kind "${proofJob.job}" is not an allowed proof job`,
    })
  }
  validateJobToolsAndBounds(proofJob, 'proof', options.pinnedTools, errors)
  if (!equalBytes(proofJob.sourceVfsRoot, root)) {
    errors.push({
      code: 'SOURCE_ROOT_MISMATCH',
      stage: 'proof',
      message: `proofJob sourceVfsRoot ${toHex(proofJob.sourceVfsRoot)} does not match ${toHex(root)}`,
    })
  }
  const boundToBuild = proofJob.inputs.some(inp => equalBytes(inp.ref, buildOut))
  if (!boundToBuild) {
    errors.push({
      code: 'PROOF_NOT_BOUND_TO_BUILD',
      stage: 'proof',
      message: `proofJob inputs do not reference buildOutputRef ${toHex(buildOut)}`,
    })
  }
  if (proofJob.expectedOutputRef !== null && !equalBytes(proofJob.expectedOutputRef, proofOut)) {
    errors.push({
      code: 'EXPECTED_OUTPUT_MISMATCH',
      stage: 'proof',
      message: `proofJob expectedOutputRef ${toHex(proofJob.expectedOutputRef)} does not match proofOutputRef ${toHex(proofOut)}`,
    })
  }
  const proofDerivationId = workbenchDerivationId(proofJob)
  if (options.proofClaim) {
    validateClaim(options.proofClaim, proofJob, proofDerivationId, proofOut, 'proof', errors)
  }

  // 3. Validate S4 release manifest linkage.
  if (!equalBytes(releaseManifest.sourceVfsRoot, root)) {
    errors.push({
      code: 'MANIFEST_SOURCE_MISMATCH',
      stage: 'release',
      message: `releaseManifest sourceVfsRoot ${toHex(releaseManifest.sourceVfsRoot)} does not match ${toHex(root)}`,
    })
  }
  const matchesBuildDrv = equalBytes(releaseManifest.derivationRef, buildDerivationId)
  const matchesProofDrv = equalBytes(releaseManifest.derivationRef, proofDerivationId)
  if (!matchesBuildDrv && !matchesProofDrv) {
    errors.push({
      code: 'MANIFEST_DERIVATION_MISMATCH',
      stage: 'release',
      message: `releaseManifest derivationRef ${toHex(releaseManifest.derivationRef)} matches neither build (${toHex(buildDerivationId)}) nor proof (${toHex(proofDerivationId)})`,
    })
  }

  if (options.expectedBuildArtifactPath !== undefined) {
    const file = releaseManifest.files.find(f => f.path === options.expectedBuildArtifactPath)
    if (!file || !equalBytes(file.sha256, buildOut)) {
      errors.push({
        code: 'MANIFEST_MISSING_BUILD_ARTIFACT',
        stage: 'release',
        message: `releaseManifest does not contain buildOutputRef at "${options.expectedBuildArtifactPath}"`,
      })
    }
  } else {
    const hasBuildArtifact = releaseManifest.files.some(f => equalBytes(f.sha256, buildOut))
    if (!hasBuildArtifact) {
      errors.push({
        code: 'MANIFEST_MISSING_BUILD_ARTIFACT',
        stage: 'release',
        message: `releaseManifest files do not contain buildOutputRef ${toHex(buildOut)}`,
      })
    }
  }

  if (errors.length > 0) {
    return { ok: false, errors }
  }
  return {
    ok: true,
    sourceVfsRoot: root,
    buildDerivationId,
    proofDerivationId,
    releaseManifestId: releaseManifestId(releaseManifest),
  }
}
