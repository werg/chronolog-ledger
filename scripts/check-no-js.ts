#!/usr/bin/env node
/**
 * Guardrail: fail if any non-allowlisted JavaScript source file exists in the repository
 * (tracked or untracked, excluding gitignored outputs).
 */
import { execFileSync } from 'node:child_process'
import { existsSync } from 'node:fs'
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
