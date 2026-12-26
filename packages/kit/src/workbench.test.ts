import { describe, expect, it } from 'vitest'
import { equalBytes, sha256, utf8 } from '@chronolog-ledger/core'
import {
  createWorkbenchDerivation,
  type PinnedTool,
  verifyDerivationChain,
  WorkbenchDerivation,
  workbenchDerivationId,
  WorkbenchOutputClaim,
} from './workbench.js'
import {
  type ReleaseManifest,
  theoremSignatureHash,
  VerifiedRegistry,
  verifyReleaseManifest,
} from './registry.js'
import {
  composeTrustReceipt,
  verifyTrustReceiptId,
} from './trust-receipt.js'

const hash = (s: string): Uint8Array => sha256(utf8(s))

const RUSTC_TOOL: PinnedTool = {
  name: 'rustc-wasm',
  pkgPath: '/pkg/rustc-wasm',
  packageRef: hash('pkg:rustc-wasm@1.85'),
  version: '1.85.0',
}
const WASM_OPT_TOOL: PinnedTool = {
  name: 'wasm-opt',
  pkgPath: '/pkg/wasm-opt',
  packageRef: hash('pkg:wasm-opt@121'),
  version: '121',
}
const RATTLE_TOOL: PinnedTool = {
  name: 'rattle-checker',
  pkgPath: '/pkg/rattle',
  packageRef: hash('pkg:rattle@1.0'),
  version: '1.0.0',
}
const LEAN_TOOL: PinnedTool = {
  name: 'lean-program',
  pkgPath: '/pkg/lean-program',
  packageRef: hash('pkg:lean-program@4.14'),
  version: '4.14.0',
}

describe('on-log derivation workbench & S4/S5 provenance chain (Spec 21 §2)', () => {
  it('deterministically builds and canonicalizes WorkbenchDerivation CBOR regardless of input ordering', () => {
    const sourceRoot = hash('vfs:repo-commit-42')
    const expectedOut = hash('wasm:built-contract')

    const drv1 = createWorkbenchDerivation({
      job: 'build-wasm',
      sourceVfsRoot: sourceRoot,
      tools: [WASM_OPT_TOOL, RUSTC_TOOL],
      inputs: [
        { name: 'lockfile', ref: hash('file:Cargo.lock') },
        { name: 'cargo-toml', ref: hash('file:Cargo.toml') },
      ],
      entrypoint: '/pkg/rustc-wasm/bin/build',
      params: { target: 'wasm32-unknown-unknown', profile: 'release' },
      maxFuel: 50_000_000_000n,
      maxMemoryBytes: 512n * 1024n * 1024n,
      expectedOutputRef: expectedOut,
    })

    const drv2 = createWorkbenchDerivation({
      job: 'build-wasm',
      sourceVfsRoot: sourceRoot,
      tools: [RUSTC_TOOL, WASM_OPT_TOOL],
      inputs: [
        { name: 'cargo-toml', ref: hash('file:Cargo.toml') },
        { name: 'lockfile', ref: hash('file:Cargo.lock') },
      ],
      entrypoint: '/pkg/rustc-wasm/bin/build',
      params: { profile: 'release', target: 'wasm32-unknown-unknown' },
      maxFuel: 50_000_000_000n,
      maxMemoryBytes: 512n * 1024n * 1024n,
      expectedOutputRef: expectedOut,
    })

    expect(equalBytes(WorkbenchDerivation.encode(drv1), WorkbenchDerivation.encode(drv2))).toBe(true)
    expect(equalBytes(workbenchDerivationId(drv1), workbenchDerivationId(drv2))).toBe(true)

    // Canonical CBOR round-trip
    const decoded = WorkbenchDerivation.decode(WorkbenchDerivation.encode(drv1))
    expect(equalBytes(workbenchDerivationId(decoded), workbenchDerivationId(drv1))).toBe(true)
    expect(decoded.tools.map(t => t.pkgPath)).toEqual(['/pkg/rustc-wasm', '/pkg/wasm-opt'])
    expect(decoded.inputs.map(i => i.name)).toEqual(['cargo-toml', 'lockfile'])
  })

  it('validates WorkbenchDerivation builder invariants', () => {
    const root = hash('vfs:root')
    const base = {
      job: 'check-lean' as const,
      sourceVfsRoot: root,
      tools: [LEAN_TOOL],
      entrypoint: '/pkg/lean-program/bin/check',
      maxFuel: 1000n,
      maxMemoryBytes: 1024n,
    }
    expect(() => createWorkbenchDerivation({ ...base, entrypoint: '   ' })).toThrow()
    expect(() => createWorkbenchDerivation({ ...base, maxFuel: 0n })).toThrow()
    expect(() => createWorkbenchDerivation({ ...base, maxMemoryBytes: 0n })).toThrow()
    expect(() => createWorkbenchDerivation({ ...base, tools: [] })).toThrow()
    expect(() =>
      createWorkbenchDerivation({
        ...base,
        tools: [{ ...LEAN_TOOL, pkgPath: '/usr/bin/lean' }],
      }),
    ).toThrow()
    expect(() =>
      createWorkbenchDerivation({
        ...base,
        tools: [LEAN_TOOL, LEAN_TOOL],
      }),
    ).toThrow()
  })

  it('verifies a complete S4/S5 source -> build -> proof -> release chain with claims and pinned tools', () => {
    const sourceRoot = hash('vfs:vault-v2')
    const wasmBytes = utf8('compiled-rattle-vault-wasm')
    const buildOutputRef = sha256(wasmBytes)
    const proofOutputRef = hash('proof-verdict:rattle-passed')

    const buildJob = createWorkbenchDerivation({
      job: 'build-wasm',
      sourceVfsRoot: sourceRoot,
      tools: [RUSTC_TOOL],
      entrypoint: '/pkg/rustc-wasm/bin/compile',
      params: { crate: 'vault' },
      maxFuel: 100_000_000n,
      maxMemoryBytes: 256n * 1024n * 1024n,
      expectedOutputRef: buildOutputRef,
    })
    const buildDrvId = workbenchDerivationId(buildJob)

    const proofJob = createWorkbenchDerivation({
      job: 'check-rattle',
      sourceVfsRoot: sourceRoot,
      tools: [RATTLE_TOOL],
      inputs: [{ name: 'artifact', ref: buildOutputRef }],
      entrypoint: '/pkg/rattle/bin/verify',
      params: { law: 'Vault.wayOut' },
      maxFuel: 400_000_000n,
      maxMemoryBytes: 128n * 1024n * 1024n,
      expectedOutputRef: proofOutputRef,
    })
    const proofDrvId = workbenchDerivationId(proofJob)

    const buildClaim: WorkbenchOutputClaim = {
      derivationRef: buildDrvId,
      outputRef: buildOutputRef,
      readSetPure: true,
      fuelUsed: 42_000_000n,
      memoryUsedBytes: 64n * 1024n * 1024n,
      exitCode: 0,
    }
    const proofClaim: WorkbenchOutputClaim = {
      derivationRef: proofDrvId,
      outputRef: proofOutputRef,
      readSetPure: true,
      fuelUsed: 120_000_000n,
      memoryUsedBytes: 48n * 1024n * 1024n,
      exitCode: 0,
    }
    expect(WorkbenchOutputClaim.decode(WorkbenchOutputClaim.encode(buildClaim)).exitCode).toBe(0)

    const indexHtml = utf8('<!doctype html><html><body>Vault</body></html>')
    const releaseManifest: ReleaseManifest = {
      derivationRef: proofDrvId,
      sourceVfsRoot: sourceRoot,
      rulesRef: hash('rules:ledger-v1'),
      libraryPackRef: hash('lib:mui-v1'),
      hostConfigPath: null,
      files: [
        { path: 'index.html', sha256: sha256(indexHtml), size: BigInt(indexHtml.length), contentType: 'text/html' },
        { path: 'vault.wasm', sha256: buildOutputRef, size: BigInt(wasmBytes.length), contentType: 'application/wasm' },
      ],
    }

    const res = verifyDerivationChain(
      sourceRoot,
      buildJob,
      buildOutputRef,
      proofJob,
      proofOutputRef,
      releaseManifest,
      {
        expectedBuildArtifactPath: 'vault.wasm',
        allowedProofJobs: ['check-rattle'],
        buildClaim,
        proofClaim,
        pinnedTools: {
          '/pkg/rustc-wasm': RUSTC_TOOL.packageRef,
          '/pkg/rattle': RATTLE_TOOL.packageRef,
        },
      },
    )
    expect(res.ok).toBe(true)
    if (res.ok) {
      expect(equalBytes(res.buildDerivationId, buildDrvId)).toBe(true)
      expect(equalBytes(res.proofDerivationId, proofDrvId)).toBe(true)
    }

    // Full cross-module integration: verify release bytes, publish in registry, compose trust receipt
    const manifestCheck = verifyReleaseManifest(
      releaseManifest,
      { 'index.html': indexHtml, 'vault.wasm': wasmBytes },
      { expectedDerivationRef: proofDrvId, expectedSourceVfsRoot: sourceRoot },
    )
    expect(manifestCheck.ok).toBe(true)

    const thm = theoremSignatureHash('Vault.wayOut')
    const reg = new VerifiedRegistry()
    reg.publish({
      kind: 'contract',
      name: 'vault',
      version: '2.0.0',
      publisher: hash('principal:owner'),
      artifactRef: buildOutputRef,
      derivationRef: buildDrvId,
      verdicts: [
        {
          checker: 'rattle',
          checkerModuleRef: RATTLE_TOOL.packageRef,
          verdict: 'passed',
          theoremSignatures: [thm],
          axioms: [],
          proofRef: proofOutputRef,
          marks: hash('marks:rattle'),
        },
      ],
      receiptId: null,
      lawsRef: hash('laws:vault'),
      theoremSignatures: [thm],
      meansRef: hash('means:vault'),
    })
    expect(reg.query({ kind: 'contract', theoremSignature: thm, policy: { requiredCheckers: ['rattle'] } })).toHaveLength(1)

    const receipt = composeTrustReceipt(
      buildOutputRef,
      [
        {
          artifactRef: buildOutputRef,
          label: 'Vault Contract',
          role: 'contract',
          dependencies: [],
          evidence: [
            {
              kind: 'proved',
              checker: 'rattle',
              checkerModuleRef: RATTLE_TOOL.packageRef,
              statementIds: ['Vault.wayOut'],
              axioms: [],
              proofRef: proofOutputRef,
            },
          ],
        },
      ],
      { requiredCheckers: ['rattle'], requireProvedRoot: true },
    )
    expect(verifyTrustReceiptId(receipt)).toBe(true)
  })

  it('fails closed when any S4/S5 chain link is broken, unpinned, or over resource limits', () => {
    const sourceRoot = hash('vfs:repo-1')
    const buildOut = hash('wasm:out-1')
    const proofOut = hash('proof:out-1')

    const buildJob = createWorkbenchDerivation({
      job: 'build-wasm',
      sourceVfsRoot: sourceRoot,
      tools: [RUSTC_TOOL],
      entrypoint: '/pkg/rustc-wasm/bin/compile',
      maxFuel: 1000n,
      maxMemoryBytes: 1024n,
      expectedOutputRef: buildOut,
    })
    const buildDrvId = workbenchDerivationId(buildJob)

    // Proof job missing buildOut in inputs -> PROOF_NOT_BOUND_TO_BUILD
    const unboundProofJob = createWorkbenchDerivation({
      job: 'check-nanoda',
      sourceVfsRoot: sourceRoot,
      tools: [LEAN_TOOL],
      inputs: [{ name: 'unrelated', ref: hash('wasm:some-other-module') }],
      entrypoint: '/pkg/lean-program/bin/check',
      maxFuel: 1000n,
      maxMemoryBytes: 1024n,
      expectedOutputRef: proofOut,
    })

    const manifest: ReleaseManifest = {
      derivationRef: buildDrvId,
      sourceVfsRoot: sourceRoot,
      rulesRef: null,
      libraryPackRef: null,
      hostConfigPath: null,
      files: [{ path: 'out.wasm', sha256: buildOut, size: 16n, contentType: 'application/wasm' }],
    }

    const unboundRes = verifyDerivationChain(sourceRoot, buildJob, buildOut, unboundProofJob, proofOut, manifest)
    expect(unboundRes.ok).toBe(false)
    if (!unboundRes.ok) {
      expect(unboundRes.errors.some(e => e.code === 'PROOF_NOT_BOUND_TO_BUILD')).toBe(true)
    }

    // Properly bound proof job, but test tampered source root, unpinned tool, over-limit claim, and manifest mismatch
    const boundProofJob = createWorkbenchDerivation({
      job: 'prove-wasi',
      sourceVfsRoot: hash('vfs:wrong-source'),
      tools: [LEAN_TOOL],
      inputs: [{ name: 'build', ref: buildOut }],
      entrypoint: '/pkg/lean-program/bin/prove',
      maxFuel: 1000n,
      maxMemoryBytes: 1024n,
      expectedOutputRef: proofOut,
    })

    const brokenManifest: ReleaseManifest = {
      derivationRef: hash('drv:unknown'),
      sourceVfsRoot: hash('vfs:wrong-manifest-source'),
      rulesRef: null,
      libraryPackRef: null,
      hostConfigPath: null,
      files: [{ path: 'out.wasm', sha256: hash('wasm:different'), size: 16n, contentType: 'application/wasm' }],
    }

    const overLimitClaim: WorkbenchOutputClaim = {
      derivationRef: buildDrvId,
      outputRef: buildOut,
      readSetPure: true,
      fuelUsed: 9999n,
      memoryUsedBytes: 512n,
      exitCode: 1,
    }

    const failRes = verifyDerivationChain(sourceRoot, buildJob, buildOut, boundProofJob, proofOut, brokenManifest, {
      buildClaim: overLimitClaim,
      pinnedTools: { '/pkg/rustc-wasm': hash('pkg:other-rustc') },
    })
    expect(failRes.ok).toBe(false)
    if (!failRes.ok) {
      const codes = new Set(failRes.errors.map(e => e.code))
      expect(codes.has('UNPINNED_TOOL')).toBe(true)
      expect(codes.has('CLAIM_FAILED')).toBe(true)
      expect(codes.has('CLAIM_EXCEEDED_LIMITS')).toBe(true)
      expect(codes.has('SOURCE_ROOT_MISMATCH')).toBe(true)
      expect(codes.has('MANIFEST_SOURCE_MISMATCH')).toBe(true)
      expect(codes.has('MANIFEST_DERIVATION_MISMATCH')).toBe(true)
      expect(codes.has('MANIFEST_MISSING_BUILD_ARTIFACT')).toBe(true)
    }
  })
})
