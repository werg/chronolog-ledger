import { spawnSync } from 'node:child_process'
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { dirname, join } from 'node:path'
import { afterEach, beforeEach, expect, it } from 'vitest'
import { Passed, restsOf } from './passed.js'

let root: string, dir: string
const put = (path: string, text: string) => { mkdirSync(dirname(join(root, path)), { recursive: true }); writeFileSync(join(root, path), text) }
beforeEach(() => {
  root = mkdtempSync(join(tmpdir(), 'passed-')); dir = join(root, '.passed')
  spawnSync('git', ['init', '-q'], { cwd: root })
  put('.gitignore', '.passed\nout\n'); put('tsconfig.json', '{}'); put('data.json', '1'); put('docs/a.md', 'a')
  put('a.ts', 'export const a = 1'); put('b.ts', 'export const b = 2')
  put('a.test.ts', "import { a } from './a.js'\nconsole.log(a)")
})
afterEach(() => { rmSync(root, { recursive: true, force: true }) })
const passed = (base = 'node 24', fresh = false) => new Passed(root, dir, [base], fresh)

it('runs a check once for the same inputs, and again for any other', async () => {
  let ran = 0
  const go = (p = passed(), also = ['v1'], name = 'x') => p.once(name, { on: ['a.ts', 'data.json'], also }, async () => `run ${++ran}`)
  expect([await go(), await go()]).toEqual(['run 1', 'run 1'])
  put('b.ts', 'other')
  expect(await go()).toBe('run 1')
  put('a.ts', 'export const a = 3')
  expect(await go()).toBe('run 2')
  expect([await go(passed(), ['v2']), await go(passed('node 25')), await go(passed(), ['v1'], 'y'), await go(passed('node 24', true))]).toEqual(['run 3', 'run 4', 'run 5', 'run 6'])
})
it('remembers no failure, and nothing whose inputs changed meanwhile', async () => {
  const p = passed(), rests = { on: ['a.ts'] }
  await expect(p.once('x', rests, async () => { throw new Error('no') })).rejects.toThrow('no')
  expect(p.recall('x', rests)).toBeNull()
  await p.once('x', rests, async () => { put('a.ts', 'changed'); return 'ok' })
  expect(p.recall('x', rests)).toBeNull()
})
it('runs again when what it left behind is gone or another', async () => {
  const p = passed(), rests = { on: ['a.ts'], leaves: ['out'] }
  await p.once('x', rests, async () => { put('out/x', '1'); return 'ok' })
  expect(p.recall('x', rests)).toBe('ok')
  put('out/x', '2')
  expect(p.recall('x', rests)).toBeNull()
  rmSync(join(root, 'out'), { recursive: true })
  expect(p.recall('x', rests)).toBeNull()
})
it('has a suite rest on what it imports and on all that is no source, and on everything where imports do not tell', async () => {
  const of = async () => { const { on, whole } = await restsOf(root, 'a.test.ts', passed().files()); return [whole, [...on].sort()] }
  const some = ['.gitignore', 'a.test.ts', 'a.ts', 'data.json', 'tsconfig.json']
  expect(await of()).toEqual([false, some])
  for (const code of ["import 'node:child_process'", "import { build } from 'esbuild'", 'await import(name)', "readFileSync('b.ts')", 'readdirSync(x)', 'new Worker(url)', "import './missing.js'"]) {
    put('a.ts', `export const a = 1\n${code}`)
    expect(await of()).toEqual([true, [...some, 'b.ts'].sort()])
  }
  put('a.ts', "import 'node:child_process'")
  expect((await restsOf(root, 'a.test.ts', passed().files(), new Set(['a.ts']))).whole).toBe(false)
  put('a.ts', "export const a = await import('./b.js')")
  expect(await of()).toEqual([false, [...some, 'b.ts'].sort()])
})
