#!/usr/bin/env node
/**
 * Guardrail: fail if any non-allowlisted JavaScript source file exists in the repository
 * (tracked or untracked, excluding gitignored outputs).
 */
import { execFileSync } from 'node:child_process'
import { existsSync, readFileSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'

const root = join(dirname(fileURLToPath(import.meta.url)), '..')
const ALLOWLIST: ReadonlySet<string> = new Set([])

const stdout = execFileSync(
  'git',
  ['ls-files', '--cached', '--others', '--exclude-standard', '--', '*.js', '*.mjs', '*.cjs', '*.jsx'],
  { cwd: root, encoding: 'utf8' },
)

const files = stdout
  .split('\n')
  .map(line => line.trim())
  .filter(line => line.length > 0 && existsSync(join(root, line)))
const unexpected = files.filter(file => !ALLOWLIST.has(file))

if (unexpected.length > 0) {
  console.error('check-no-js FAILED: non-allowlisted JavaScript files found:')
  for (const file of unexpected) console.error(`  - ${file}`)
  console.error('Author all source and script files in TypeScript (.ts/.tsx/.mts).')
  process.exit(1)
}

console.log(`check-no-js ok (${files.length} allowlisted, 0 unexpected)`)

// TypeScript hygiene check: forbid `@ts-ignore`, `@ts-nocheck`, and new explicit `any`.
const tsFiles = execFileSync(
  'git',
  ['ls-files', '--cached', '--others', '--exclude-standard', '--', '*.ts', '*.tsx', '*.mts', '*.cts'],
  { cwd: root, encoding: 'utf8' },
).split('\n').map(l => l.trim()).filter(l => l.length > 0 && existsSync(join(root, l)))
const ALLOWED_ANY: ReadonlyMap<string, number> = new Map([
  ['packages/ui/src/pack.ts', 1],
  ['packages/ui/src/release.test.ts', 1],
])
const ANY_RE = new RegExp(`(?::\\s*a` + `ny\\b|\\bas\\s+a` + `ny\\b|<a` + `ny>|Array<\\s*a` + `ny\\s*>|Record<[^,>\\n]+,\\s*a` + `ny\\s*>|\\ba` + `ny\\s*\\[\\])`, 'g')
const SUPPRESS_RE = /^\s*\/\/\s*(@ts-ignore|@ts-nocheck)\b/gm
const stripCode = (s: string): string => s.replace(/\/\*[\s\S]*?\*\//g, '').replace(/\/\/[^\n]*/g, '').replace(/(["'`])(?:\\.|(?!\1)[^\\\n])*\1/g, ' ')
const hygieneErrors: string[] = []
for (const file of tsFiles) {
  const raw = readFileSync(join(root, file), 'utf8')
  for (const m of raw.matchAll(SUPPRESS_RE)) hygieneErrors.push(`${file}: forbidden ${m[1]}`)
  const count = stripCode(raw).match(ANY_RE)?.length ?? 0
  const limit = ALLOWED_ANY.get(file) ?? 0
  if (count > limit) hygieneErrors.push(`${file}: ${count} explicit \`any\` usage(s) (allowed: ${limit})`)
}
if (hygieneErrors.length > 0) {
  console.error('TypeScript hygiene FAILED:\n' + hygieneErrors.map(e => `  - ${e}`).join('\n'))
  process.exit(1)
}
