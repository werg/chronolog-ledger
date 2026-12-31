/**
 * Developer CLI for inspecting the ledger's laws-based axiom system and checking Rattle `.law` proofs:
 *
 *   pnpm laws:inspect
 *   pnpm laws:inspect --verify <file.law> <contract.wasm> <contract.proof>
 */
import { existsSync, readdirSync, readFileSync } from 'node:fs'
import { join, relative, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { toHex } from '@chronolog-ledger/core'
import { lawFromRattle, type RattleLawSpec } from '@chronolog-ledger/runtime'

const root = fileURLToPath(new URL('..', import.meta.url))
const args = process.argv.slice(2)

function countTheorems(path: string): string[] {
  if (!existsSync(path)) return []
  const src = readFileSync(path, 'utf8')
  return [...src.matchAll(/^\s*theorem\s+([A-Za-z0-9_']+)/gm)].map(m => m[1]!)
}

function listContractProofBases(): { readonly name: string; readonly dir: string; readonly theorems: readonly string[] }[] {
  const dirs = [
    join(root, 'crates/book/strike'),
    ...readdirSync(join(root, 'crates/contracts'), { withFileTypes: true }).filter(d => d.isDirectory()).map(d => join(root, 'crates/contracts', d.name)),
    ...readdirSync(join(root, 'crates/examples'), { withFileTypes: true }).filter(d => d.isDirectory()).map(d => join(root, 'crates/examples', d.name)),
  ]
  const bases: { readonly name: string; readonly dir: string; readonly theorems: readonly string[] }[] = []
  for (const dir of dirs) {
    const proofDir = join(dir, 'proof')
    if (!existsSync(proofDir)) continue
    const leanFiles = readdirSync(proofDir).filter(f => f.endsWith('.lean')).sort()
    const theorems = leanFiles.flatMap(f => countTheorems(join(proofDir, f)))
    if (theorems.length > 0) bases.push({ name: relative(root, dir), dir: relative(root, proofDir), theorems })
  }
  return bases
}

function countMainKernelTheorems(): number {
  const src = readFileSync(join(root, 'formal/lean/CheckAxioms.lean'), 'utf8')
  const block = src.match(/def mainTheorems[^[]*\[([\s\S]*?)\]/u)?.[1] ?? ''
  return [...block.matchAll(/`[A-Za-z0-9_.]+/gu)].length
}

function pinnedModules(): readonly { readonly name: string; readonly hash: string }[] {
  const text = readFileSync(join(root, 'crates/modules.sha256'), 'utf8')
  return text.trim().split('\n').filter(Boolean).map(line => {
    const [hash, name] = line.trim().split(/\s+/u)
    return { name: name ?? '', hash: hash ?? '' }
  })
}

async function verifyLawFile(lawPath: string, contractPath: string, proofPath: string): Promise<void> {
  const checkerPkg = await import(resolve(root, 'examples/fund/node_modules/@chronolog/proof-checker/index.mjs')) as {
    readLaw(bytes: Uint8Array): { readonly spec: RattleLawSpec; readonly shell: Uint8Array | null }
    checkerOf(law: unknown): Uint8Array
    checkClaim(asked: { readonly spec: RattleLawSpec; readonly shell: Uint8Array | null; readonly checker: Uint8Array; readonly contract: Uint8Array; readonly proof: Uint8Array }): {
      readonly verdict: 'passed' | 'refused' | 'not judged'
      readonly status: number
      readonly reason: string
      readonly module: Uint8Array
      readonly proof: Uint8Array
      readonly marks: Uint8Array | null
      readonly fuel: bigint
    }
  }
  const law = checkerPkg.readLaw(new Uint8Array(readFileSync(resolve(lawPath))))
  const canonical = lawFromRattle(law.spec, 'answer')
  const checker = checkerPkg.checkerOf(law)
  const contract = new Uint8Array(readFileSync(resolve(contractPath)))
  const proof = new Uint8Array(readFileSync(resolve(proofPath)))
  const started = performance.now()
  const result = checkerPkg.checkClaim({ ...law, checker, contract, proof })
  console.log(JSON.stringify({
    lawId: canonical.idHex,
    law: canonical.law,
    verdict: result.verdict,
    status: result.status,
    reason: result.reason,
    module: toHex(result.module),
    proof: toHex(result.proof),
    marks: result.marks ? toHex(result.marks) : null,
    fuel: result.fuel.toString(),
    elapsedMs: Math.round(performance.now() - started),
  }, null, 2))
  if (result.verdict !== 'passed') process.exitCode = 1
}

if (args[0] === '--verify') {
  const [, lawPath, contractPath, proofPath] = args
  if (!lawPath || !contractPath || !proofPath) {
    console.error('Usage: pnpm laws:inspect --verify <file.law> <contract.wasm> <contract.proof>')
    process.exit(2)
  }
  await verifyLawFile(lawPath, contractPath, proofPath)
} else {
  const bases = listContractProofBases()
  const totalBaseTheorems = bases.reduce((n, b) => n + b.theorems.length, 0)
  const modules = pinnedModules()
  console.log('Chronolog Ledger — Laws & Axiom System Inventory')
  console.log('================================================')
  console.log(`Kernel Lean main theorems (CheckAxioms.lean): ${countMainKernelTheorems()}`)
  console.log(`Aeneas-proved Rust bases (${bases.length} crates, ${totalBaseTheorems} theorems):`)
  for (const base of bases) {
    console.log(`  - ${base.name} (${base.theorems.length}): ${base.theorems.join(', ')}`)
  }
  console.log(`Pinned deterministic WASM modules (crates/modules.sha256): ${modules.length}`)
  for (const m of modules) {
    console.log(`  - ${m.name}: ${m.hash.slice(0, 16)}…`)
  }
  const fundLawPath = join(root, 'examples/fund/proved/fund.json')
  if (existsSync(fundLawPath)) {
    const fund = JSON.parse(readFileSync(fundLawPath, 'utf8')) as { readonly law: RattleLawSpec; readonly verdicts: Record<string, { readonly verdict: string; readonly module: string }> }
    const canonical = lawFromRattle(fund.law, 'answer')
    console.log(`Example Rattle law (examples/fund/proved/fund.law):`)
    console.log(`  - Chronolog lawId: ${canonical.idHex}`)
    console.log(`  - Proved strategies: ${Object.entries(fund.verdicts).map(([k, v]) => `${k} (${v.verdict}, ${v.module.slice(0, 12)}…)`).join(', ')}`)
  }
}
