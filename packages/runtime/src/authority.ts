import {
  checkedUint, committeeConfigHash, domainDeclarationHash, domainDeclarationProblem, domainStateRoot, equalBytes,
  fixedBytes, inputFrontierHash, registryEntryProblem, type DomainDeclaration, type RegistryEntry,
  principalId, StateTable, toHex, utf8, type Bytes32, type CommittedAuthorityLink,
  type SettlementBatchInput, type VerifiedAuthorityCut, type VerifiedClaim,
} from '@chronolog-ledger/core'
import type { AuthoritySnapshot } from '@chronolog-ledger/crl-ref'
import { certifyInput, digest, encode, requireRule, type CertificateSource, type CommitteeBinding } from './certificates.js'
import { domainClaim } from './claims.js'

export interface ProgramSeal {
  domainId: string
  contractHash: Bytes32
  programHash: Bytes32
  configHash: Bytes32
}

export interface AuthorityUpdate {
  height: bigint
  effectiveTimeMs: bigint
  register?: readonly Uint8Array[]
  revokePrincipals?: readonly Bytes32[]
  revokeCaps?: readonly Bytes32[]
  sealPrograms?: readonly ProgramSeal[]
  /** Interpreter and proof-verifier registry entries. A name, once registered, keeps its program. */
  registryEntries?: readonly RegistryEntry[]
  /**
   * Sovereign domain declarations: lane, finality verifier, privacy, interpreters and proof verifiers.
   * Rotation at a cut (SOVEREIGN_DOMAINS.md §7) is not implemented, so a declaration is fixed once made.
   */
  declareDomains?: readonly DomainDeclaration[]
  /** Complete active grant set when supplied. */
  caps?: AuthoritySnapshot['caps']
}

export function linkOf(cut: VerifiedAuthorityCut): CommittedAuthorityLink {
  const { authorityHeight, authorityStatementHash, authorityRoot } = cut
  return { authorityHeight, authorityStatementHash, authorityRoot }
}

export function cutOf(snapshot: AuthoritySnapshot): VerifiedAuthorityCut {
  return { ...linkOf(snapshot), authorityTimeMs: snapshot.authorityTimeMs, authorityAssurance: snapshot.authorityAssurance }
}

export function authenticatedKey(snapshot: AuthoritySnapshot, id: Bytes32): Uint8Array {
  const key = snapshot.keys.get(toHex(id))
  requireRule(key && !snapshot.revokedPrincipals?.has(toHex(id)), 'auth:unknown_or_revoked')
  return key
}

export class AuthorityHistory {
  private readonly entries = new Map<bigint, {
    snapshot: AuthoritySnapshot
    claim: VerifiedClaim
    seals: ReadonlyMap<string, Bytes32>
    declarations: ReadonlyMap<string, DomainDeclaration>
    registry: ReadonlyMap<string, RegistryEntry>
  }>()
  constructor(private readonly logId: Bytes32, private readonly binding: CommitteeBinding) {}

  get height() { return BigInt(this.entries.size) }
  at(height: bigint) { return structuredClone(this.entries.get(height)?.snapshot) }
  isSealed(height: bigint, binding: ProgramSeal) {
    const seal = this.entries.get(height)?.seals.get(binding.domainId)
    return !!seal && equalBytes(seal, digest(binding))
  }
  /** The declaration of `domainId` in force at `height`, if the authority domain has one. */
  declaration(height: bigint, domainId: string): DomainDeclaration | undefined {
    return structuredClone(this.entries.get(height)?.declarations.get(domainId))
  }
  registryEntry(height: bigint, registry: RegistryEntry['registry'], name: string): RegistryEntry | undefined {
    return structuredClone(this.entries.get(height)?.registry.get(registry + ':' + name))
  }
  claim(height: bigint) {
    const entry = this.entries.get(height)
    requireRule(entry, 'AUTHORITY_EXECUTION_UNVERIFIED')
    return entry.claim
  }
  resolve(cut: VerifiedAuthorityCut) {
    const a = this.at(cut.authorityHeight)
    requireRule(a && equalBytes(a.authorityStatementHash, cut.authorityStatementHash) &&
      a.authorityTimeMs === cut.authorityTimeMs && a.authorityAssurance === cut.authorityAssurance,
    'AUTHORITY_EXECUTION_UNVERIFIED')
    requireRule(equalBytes(a.authorityRoot, cut.authorityRoot), 'AUTHORITY_EXECUTION_ROOT_MISMATCH')
    return a
  }

  append(update: AuthorityUpdate, source: CertificateSource, verifiedAtMs: bigint): VerifiedAuthorityCut {
    const prior = this.at(this.height)
    const { height, effectiveTimeMs } = update
    requireRule(height === this.height + 1n && checkedUint(effectiveTimeMs) >= (prior?.authorityTimeMs ?? 0n),
      'AUTHORITY_CHAIN_MISMATCH')
    const keys = new Map(prior?.keys)
    for (const key of update.register ?? []) keys.set(toHex(principalId(fixedBytes(key, 1952))), key)
    const revokedPrincipals = new Set(prior?.revokedPrincipals)
    const revokedCaps = new Set(prior?.revokedCaps)
    for (const id of update.revokePrincipals ?? []) revokedPrincipals.add(toHex(fixedBytes(id)))
    for (const id of update.revokeCaps ?? []) revokedCaps.add(toHex(fixedBytes(id)))
    const caps = update.caps ?? prior?.caps ?? []
    const seals = new Map(this.entries.get(this.height)?.seals)
    for (const binding of update.sealPrograms ?? []) {
      fixedBytes(binding.programHash)
      fixedBytes(binding.contractHash)
      fixedBytes(binding.configHash)
      const old = seals.get(binding.domainId), seal = digest(binding)
      requireRule(!old || equalBytes(old, seal), 'BINDING_ALREADY_SEALED')
      seals.set(binding.domainId, seal)
    }
    const registered = new Map(this.entries.get(this.height)?.registry)
    for (const e of update.registryEntries ?? []) {
      const problem = registryEntryProblem(e)
      requireRule(!problem, 'REGISTRY_ENTRY_INVALID:' + problem)
      const key = e.registry + ':' + e.name, old = registered.get(key)
      requireRule(!old || (equalBytes(old.ref, e.ref) && old.profile === e.profile), 'REGISTRY_ENTRY_SEALED')
      registered.set(key, structuredClone(e))
    }
    const declarations = new Map(this.entries.get(this.height)?.declarations)
    for (const d of update.declareDomains ?? []) {
      const problem = domainDeclarationProblem(d)
      requireRule(!problem, 'DECLARATION_INVALID:' + problem)
      requireRule(d.interpreters.every(n => registered.has('interpreter:' + n)) &&
        d.proofVerifiers.every(n => registered.has('proof:' + n)), 'DECLARATION_INVALID:unregistered')
      const old = declarations.get(d.domainId)
      requireRule(!old || equalBytes(domainDeclarationHash(old), domainDeclarationHash(d)), 'DECLARATION_ALREADY_SEALED')
      declarations.set(d.domainId, structuredClone(d))
    }
    const byId = ([a]: [string, Bytes32], [b]: [string, Bytes32]) => a < b ? -1 : a > b ? 1 : 0
    const declared = [...declarations].map(([id, d]): [string, Bytes32] => [id, domainDeclarationHash(d)]).sort(byId)
    const entries = [...registered].map(([key, e]): [string, Bytes32] => [key, digest([e.ref, e.profile])]).sort(byId)
    const registry = encode({ keys: [...keys].sort(byId), seals: [...seals].sort(byId), declarations: declared,
      registryEntries: entries,
      revokedPrincipals: [...revokedPrincipals].sort(), revokedCaps: [...revokedCaps].sort(), caps })
    const logId = this.logId, domainId = 'authority'
    const configHash = committeeConfigHash(this.binding.committee)
    const programHash = digest(['authority', 'registry'])
    const contractHash = digest([programHash, configHash])
    const topics = new StateTable('domain/topics/v1').set(utf8('registry'), registry)
    const header = { logId, domainId, paramsRoot: configHash, topicsRoot: topics.root, prefixBindingsRoot: null,
      headsRoot: null, sealsRoot: null, requestRoot: null, receiptsRoot: null }
    const authorityRoot = domainStateRoot(header)
    const witness = encode({ header, topicProof: topics.prove(utf8('registry')) })
    const predecessorHash = prior?.authorityStatementHash ?? null
    const inputCommitment = digest(update)
    const statementHash = digest([logId, domainId, height, predecessorHash, inputCommitment, effectiveTimeMs])
    const snapshot: AuthoritySnapshot = { keys, revokedPrincipals, revokedCaps, caps, authorityRoot,
      authorityHeight: height, authorityStatementHash: statementHash, authorityTimeMs: effectiveTimeMs,
      authorityAssurance: 'local-replay' }
    const coverage: SettlementBatchInput = { kind: 'settlement-batch', orderingMode: 'settled-sequence',
      logId, domainId, contractHash, epoch: 1n, height, statementHash, predecessorHash,
      inputCommitment, factCount: height, effectiveTimeMs, throughMs: null, authorityLink: linkOf(snapshot),
      dependencies: {}, closedEnvironment: true }
    const cert = certifyInput(coverage, source, this.binding)
    const execution = { inputFrontierHash: inputFrontierHash(coverage), domainStateRoot: authorityRoot, statementFuelUsed: 1n }
    const claim = domainClaim({ coverage, execution, ...cert, programHash, configHash, bindingSealed: true, witness, verifiedAtMs })
    requireRule(height === this.height + 1n, 'AUTHORITY_CHAIN_MISMATCH')
    this.entries.set(height, { snapshot: structuredClone(snapshot), claim, seals, declarations, registry: registered })
    return structuredClone(cutOf(snapshot))
  }
}
