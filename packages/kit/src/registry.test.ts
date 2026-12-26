import { describe, expect, it } from 'vitest'
import { equalBytes, sha256, utf8 } from '@chronolog-ledger/core'
import {
  MultiCheckerVerdict,
  RegistryEntry,
  registryEntryId,
  RegistryLogEvent,
  ReleaseManifest,
  releaseManifestId,
  theoremSignatureHash,
  VerifiedRegistry,
  verifyReleaseManifest,
} from './registry.js'

const hash = (s: string): Uint8Array => sha256(utf8(s))

const PUBLISHER = hash('principal:publisher-alice')
const LEAN_MOD = hash('pkg/lean-program.wasm@v4.14')
const NANODA_MOD = hash('pkg/nanoda.wasm@v1.0')
const RATTLE_MOD = hash('pkg/rattle-checker.wasm@v1.0')

describe('decentralized verified registries & S4 release manifests (Spec 21 §3)', () => {
  it('encodes all 5 RegistryEntry kinds, reduces log events, forks cleanly, and filters by policy', () => {
    const thmCanLeave = theoremSignatureHash('Pool.always_can_leave : ∀ s, CanLeave s')
    const thmTruthfulFinality = theoremSignatureHash('Ui.TruthfulFinality : ∀ r, FinalShown r → IsFinal r')
    const thmStrategySafe = theoremSignatureHash('Wasm.Promise.FileKeeps StrategyLaw file')
    const rulesRef = hash('ledger-rules:v1')
    const libPackRef = hash('lib-pack:radix-v1')

    const leanVerdict = (sigs: Uint8Array[], axioms: string[] = ['propext', 'Classical.choice']): MultiCheckerVerdict => ({
      checker: 'lean',
      checkerModuleRef: LEAN_MOD,
      verdict: 'passed',
      theoremSignatures: sigs,
      axioms,
      proofRef: hash(`proof:lean:${sigs.length}`),
      marks: hash('marks:lean'),
    })
    const nanodaVerdict = (sigs: Uint8Array[], axioms: string[] = ['propext', 'Classical.choice']): MultiCheckerVerdict => ({
      checker: 'nanoda',
      checkerModuleRef: NANODA_MOD,
      verdict: 'passed',
      theoremSignatures: sigs,
      axioms,
      proofRef: hash(`proof:nanoda:${sigs.length}`),
      marks: hash('marks:nanoda'),
    })
    const rattleVerdict = (sigs: Uint8Array[]): MultiCheckerVerdict => ({
      checker: 'rattle',
      checkerModuleRef: RATTLE_MOD,
      verdict: 'passed',
      theoremSignatures: sigs,
      axioms: [],
      proofRef: hash('proof:rattle'),
      marks: hash('marks:rattle'),
    })

    const contractEntry: RegistryEntry = {
      kind: 'contract',
      name: 'amm-pool',
      version: '1.0.0',
      publisher: PUBLISHER,
      artifactRef: hash('wasm:amm-pool'),
      derivationRef: hash('drv:amm-pool'),
      verdicts: [leanVerdict([thmCanLeave])],
      receiptId: hash('receipt:amm-pool'),
      lawsRef: null,
      theoremSignatures: [thmCanLeave],
      meansRef: hash('means:amm-pool'),
    }

    const lawEntry: RegistryEntry = {
      kind: 'law',
      name: 'fund-strategy-law',
      version: '1.0.0',
      publisher: PUBLISHER,
      artifactRef: hash('laws:fund-strategy'),
      derivationRef: hash('drv:fund-strategy-law'),
      verdicts: [rattleVerdict([thmStrategySafe])],
      receiptId: null,
      lawsSpecRef: hash('laws-spec:fund-strategy'),
      exitRef: hash('wasm:fund-way-out'),
      theoremSignatures: [thmStrategySafe],
      checkerModuleRefs: [RATTLE_MOD],
    }

    const uiEntry: RegistryEntry = {
      kind: 'ui',
      name: 'pool-radix-skin',
      version: '2.1.0',
      publisher: PUBLISHER,
      artifactRef: hash('ui:pool-radix-skin'),
      derivationRef: hash('drv:pool-radix-skin'),
      verdicts: [leanVerdict([thmTruthfulFinality]), nanodaVerdict([thmTruthfulFinality])],
      receiptId: hash('receipt:pool-radix-skin'),
      targetRulesRef: rulesRef,
      libraryPackRef: libPackRef,
      releaseManifestRef: hash('manifest:pool-radix-skin'),
      theoremSignatures: [thmTruthfulFinality],
      tier: 'tier-3',
    }

    const libPackEntry: RegistryEntry = {
      kind: 'library-pack',
      name: 'radix-pack',
      version: '1.0.0',
      publisher: PUBLISHER,
      artifactRef: libPackRef,
      derivationRef: hash('drv:radix-pack'),
      verdicts: [],
      receiptId: null,
      dtsTableRef: hash('dts:radix.json'),
      elementCount: 42,
      browserAttestations: [
        { engine: 'chromium', engineVersion: '132.0', suiteRef: hash('suite:seen'), passed: true, casesPassed: 64, attestationRef: hash('att:chr') },
        { engine: 'firefox', engineVersion: '134.0', suiteRef: hash('suite:seen'), passed: true, casesPassed: 64, attestationRef: hash('att:ff') },
        { engine: 'webkit', engineVersion: '18.2', suiteRef: hash('suite:seen'), passed: true, casesPassed: 64, attestationRef: hash('att:wk') },
      ],
    }

    const toolPkgEntry: RegistryEntry = {
      kind: 'tool-pkg',
      name: 'nanoda',
      version: '1.0.0',
      publisher: PUBLISHER,
      artifactRef: NANODA_MOD,
      derivationRef: hash('drv:nanoda-pkg'),
      verdicts: [],
      receiptId: null,
      pkgPath: '/pkg/nanoda',
      runtime: 'wasi-proc-v3',
      libRootRef: hash('cas:nanoda-lib'),
    }

    // Canonical CBOR round-trip for every kind
    for (const entry of [contractEntry, lawEntry, uiEntry, libPackEntry, toolPkgEntry]) {
      const encoded = RegistryEntry.encode(entry)
      const decoded = RegistryEntry.decode(encoded)
      expect(equalBytes(registryEntryId(decoded), registryEntryId(entry))).toBe(true)
    }

    // Build registry by reducing canonical log events, including attaching an independent nanoda verdict later.
    const contractId = registryEntryId(contractEntry)
    const events: RegistryLogEvent[] = [
      { kind: 'publish', entry: contractEntry },
      { kind: 'publish', entry: lawEntry },
      { kind: 'publish', entry: uiEntry },
      { kind: 'publish', entry: libPackEntry },
      { kind: 'publish', entry: toolPkgEntry },
      { kind: 'addVerdict', entryId: contractId, verdict: nanodaVerdict([thmCanLeave]) },
    ]
    for (const ev of events) {
      const roundTripped = RegistryLogEvent.decode(RegistryLogEvent.encode(ev))
      expect(roundTripped.kind).toBe(ev.kind)
    }

    const reg = VerifiedRegistry.fromEvents(events)
    expect(reg.size).toBe(5)

    // Query contracts by theorem signature requiring dual checkers (lean + nanoda)
    const dualContracts = reg.query({
      kind: 'contract',
      theoremSignature: thmCanLeave,
      policy: { requiredCheckers: ['lean', 'nanoda'], pinnedCheckers: { lean: LEAN_MOD, nanoda: NANODA_MOD } },
    })
    expect(dualContracts).toHaveLength(1)
    expect(dualContracts[0]!.entry.name).toBe('amm-pool')

    // Query laws requiring Rattle bytecode proof
    const rattleLaws = reg.query({
      kind: 'law',
      theoremSignature: thmStrategySafe,
      policy: { requiredCheckers: ['rattle'] },
    })
    expect(rattleLaws).toHaveLength(1)
    expect(rattleLaws[0]!.entry.name).toBe('fund-strategy-law')

    // Query alternative UIs by targetRulesRef + libraryPackRef + dual checker
    const uis = reg.query({
      kind: 'ui',
      targetRulesRef: rulesRef,
      libraryPackRef: libPackRef,
      policy: { requiredCheckers: ['lean', 'nanoda'], requireDerivation: true },
    })
    expect(uis).toHaveLength(1)
    expect(uis[0]!.entry.name).toBe('pool-radix-skin')

    // Query Library Packs requiring all 3 browsers
    const packs = reg.query({
      kind: 'library-pack',
      policy: { requireAllThreeBrowsers: true },
    })
    expect(packs).toHaveLength(1)

    // Query /pkg/* Wasm tool
    const tools = reg.query({ kind: 'tool-pkg', pkgPath: '/pkg/nanoda' })
    expect(tools).toHaveLength(1)

    // Forking isolates revocations and local verdicts from the parent registry
    const forked = reg.fork()
    forked.revoke(contractId, 'superseded locally')
    expect(forked.query({ kind: 'contract' })).toHaveLength(0)
    expect(forked.query({ kind: 'contract', includeRevoked: true })).toHaveLength(1)
    expect(reg.query({ kind: 'contract' })).toHaveLength(1)
  })

  it('rejects entries with forbidden Lean axioms, refused verdicts, or incomplete 3-browser attestations', () => {
    const reg = new VerifiedRegistry()
    const sig = theoremSignatureHash('Bad.thm')

    const badAxiomContract: RegistryEntry = {
      kind: 'contract',
      name: 'bad-axiom',
      version: '0.1.0',
      publisher: PUBLISHER,
      artifactRef: hash('wasm:bad-axiom'),
      derivationRef: hash('drv:bad-axiom'),
      verdicts: [
        {
          checker: 'lean',
          checkerModuleRef: LEAN_MOD,
          verdict: 'passed',
          theoremSignatures: [sig],
          axioms: ['propext', 'sorryAx'],
          proofRef: hash('proof:sorry'),
          marks: null,
        },
      ],
      receiptId: null,
      lawsRef: null,
      theoremSignatures: [sig],
      meansRef: null,
    }
    reg.publish(badAxiomContract)

    // Forbidden axiom fails requiredCheckers: ['lean']
    expect(reg.query({ kind: 'contract', policy: { requiredCheckers: ['lean'] } })).toHaveLength(0)

    // Refused verdict disqualifies an otherwise passing entry
    const contestedId = reg.publish({
      ...badAxiomContract,
      name: 'contested',
      artifactRef: hash('wasm:contested'),
      verdicts: [
        {
          checker: 'lean',
          checkerModuleRef: LEAN_MOD,
          verdict: 'passed',
          theoremSignatures: [sig],
          axioms: ['propext'],
          proofRef: hash('proof:ok'),
          marks: hash('marks:ok'),
        },
      ],
    })
    expect(reg.query({ kind: 'contract', policy: { requiredCheckers: ['lean'] } })).toHaveLength(1)

    reg.addVerdict(contestedId, {
      checker: 'nanoda',
      checkerModuleRef: NANODA_MOD,
      verdict: 'refused',
      theoremSignatures: [sig],
      axioms: [],
      proofRef: hash('proof:ok'),
      marks: null,
    })
    expect(reg.query({ kind: 'contract', policy: { requiredCheckers: ['lean'] } })).toHaveLength(0)

    // Library pack missing WebKit fails requireAllThreeBrowsers
    reg.publish({
      kind: 'library-pack',
      name: 'two-browser-only',
      version: '0.1.0',
      publisher: PUBLISHER,
      artifactRef: hash('lib:two-browsers'),
      derivationRef: null,
      verdicts: [],
      receiptId: null,
      dtsTableRef: hash('dts:two'),
      elementCount: 10,
      browserAttestations: [
        { engine: 'chromium', engineVersion: '132', suiteRef: hash('s'), passed: true, casesPassed: 20, attestationRef: hash('a1') },
        { engine: 'firefox', engineVersion: '134', suiteRef: hash('s'), passed: true, casesPassed: 20, attestationRef: hash('a2') },
      ],
    })
    expect(reg.query({ kind: 'library-pack', policy: { requireAllThreeBrowsers: true } })).toHaveLength(0)
  })

  it('verifies S4 ReleaseManifest hashes and rejects host-mutated HTML/JS and extraneous files', () => {
    const indexHtml = utf8('<!doctype html><html><script type="module" src="assets/screen.js"></script></html>')
    const screenJs = utf8('export const mount = () => "verified";')
    const appWasm = utf8('wasm-binary-bytes')
    const hostConfig = utf8('{"relay":"wss://example.invalid"}')

    const drvRef = hash('drv:release-build-1')
    const sourceRoot = hash('vfs:source-commit-1')
    const rulesRef = hash('rules:ledger-v1')
    const libPackRef = hash('lib-pack:mui-v1')

    const manifest: ReleaseManifest = {
      derivationRef: drvRef,
      sourceVfsRoot: sourceRoot,
      rulesRef,
      libraryPackRef: libPackRef,
      hostConfigPath: 'host-config.json',
      files: [
        { path: 'app.wasm', sha256: sha256(appWasm), size: BigInt(appWasm.length), contentType: 'application/wasm' },
        { path: 'assets/screen.js', sha256: sha256(screenJs), size: BigInt(screenJs.length), contentType: 'application/javascript' },
        { path: 'index.html', sha256: sha256(indexHtml), size: BigInt(indexHtml.length), contentType: 'text/html' },
      ],
    }

    // Canonical CBOR round-trip
    const roundTripped = ReleaseManifest.decode(ReleaseManifest.encode(manifest))
    expect(equalBytes(releaseManifestId(roundTripped), releaseManifestId(manifest))).toBe(true)

    const cleanFiles = new Map<string, Uint8Array>([
      ['app.wasm', appWasm],
      ['assets/screen.js', screenJs],
      ['index.html', indexHtml],
      ['host-config.json', hostConfig],
    ])

    // Valid release passes with derivation & pin linkage checks
    const okRes = verifyReleaseManifest(manifest, cleanFiles, {
      expectedDerivationRef: drvRef,
      expectedSourceVfsRoot: sourceRoot,
      expectedRulesRef: rulesRef,
      expectedLibraryPackRef: libPackRef,
    })
    expect(okRes.ok).toBe(true)
    if (okRes.ok) {
      expect(okRes.fileCount).toBe(3)
      expect(equalBytes(okRes.manifestId, releaseManifestId(manifest))).toBe(true)
    }

    // Host injects a <script> tag into index.html -> HOST_MUTATED_ASSET
    const mutatedHtmlFiles = new Map(cleanFiles)
    mutatedHtmlFiles.set('index.html', utf8('<!doctype html><script>steal()</script>'))
    const mutatedRes = verifyReleaseManifest(manifest, mutatedHtmlFiles)
    expect(mutatedRes.ok).toBe(false)
    if (!mutatedRes.ok) {
      expect(mutatedRes.errors.some(e => e.code === 'HOST_MUTATED_ASSET' && e.path === 'index.html')).toBe(true)
    }

    // Host drops an extra unmanifested JS file -> EXTRANEOUS_EXECUTABLE_FILE
    const extraJsFiles = new Map(cleanFiles)
    extraJsFiles.set('assets/injected.js', utf8('alert(1)'))
    const extraRes = verifyReleaseManifest(manifest, extraJsFiles)
    expect(extraRes.ok).toBe(false)
    if (!extraRes.ok) {
      expect(extraRes.errors.some(e => e.code === 'EXTRANEOUS_EXECUTABLE_FILE' && e.path === 'assets/injected.js')).toBe(true)
    }

    // Host tries to set hostConfigPath to an executable .js file -> INVALID_HOST_CONFIG_PATH
    const badHostConfig: ReleaseManifest = { ...manifest, hostConfigPath: 'host-config.js' }
    const badHostRes = verifyReleaseManifest(badHostConfig, cleanFiles)
    expect(badHostRes.ok).toBe(false)
    if (!badHostRes.ok) {
      expect(badHostRes.errors.some(e => e.code === 'INVALID_HOST_CONFIG_PATH')).toBe(true)
    }

    // Mismatched derivation pin -> DERIVATION_MISMATCH
    const wrongDrvRes = verifyReleaseManifest(manifest, cleanFiles, { expectedDerivationRef: hash('drv:other') })
    expect(wrongDrvRes.ok).toBe(false)
    if (!wrongDrvRes.ok) {
      expect(wrongDrvRes.errors.some(e => e.code === 'DERIVATION_MISMATCH')).toBe(true)
    }
  })
})
