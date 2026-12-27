import { spawnSync } from 'node:child_process'
import { cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { afterAll, describe, expect, it } from 'vitest'

/** The timer of `runMember` in every order of events up to a bound, with the functions that it runs itself (TLA-ts over formal/tla/Wake.tla.ts). */
const root = fileURLToPath(new URL('..', import.meta.url)), dir = mkdtempSync(join(tmpdir(), 'wake-')), MODEL = 'formal/tla/Wake.tla.ts', CODE = 'packages/runtime/src/wake.ts'
afterAll(() => { rmSync(dir, { recursive: true, force: true }) })
function check(name: string, change: (code: string) => string) {
  const at = (path: string) => join(dir, name, path), code = readFileSync(join(root, CODE), 'utf8')
  for (const path of [MODEL, CODE]) mkdirSync(dirname(at(path)), { recursive: true })
  cpSync(join(root, MODEL), at(MODEL))
  writeFileSync(at(CODE), change(code))
  if (name !== 'as-it-is') expect(change(code)).not.toBe(code)
  const { stdout, stderr } = spawnSync(process.execPath, [join(root, 'node_modules/tla/dist/cli.js'), '-workers', '1', at(MODEL)], { encoding: 'utf8', cwd: join(dir, name) })
  return stdout + stderr
}
describe('when a member looks again', () => {
  it('forgets nothing, is soon, and tries nothing without end', () => {
    const said = check('as-it-is', code => code)
    expect(said).toContain('No error has been found')
    expect(Number(/(\d+) distinct states found/.exec(said)?.[1])).toBeGreaterThan(3_000)
  })
  it('would be put off for good if each change set the timer anew', () => {
    expect(check('anew', code => code.replace('return set !== null && set <= at ? set : at', 'return at'))).toMatch(/Invariant soon is violated/)
  })
  it('would try without end if it did not rest', () => {
    expect(check('restless', code => code.replace('gather * 2 ** vain', 'gather'))).toMatch(/Invariant seldom is violated/)
  })
})
