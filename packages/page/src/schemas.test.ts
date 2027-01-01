import { readFile } from 'node:fs/promises'
import { makeApp } from '@chronolog/ui/app'
import { expect, it } from 'vitest'
import { programs } from '../scripts/apps.js'
import { wireTypes } from '../scripts/wire.js'

it('has the types that the apps are told and say things in, as Lean has them', async () => {
  expect(await readFile(new URL('./schemas.ts', import.meta.url), 'utf8'), 'run `pnpm ui all`').toBe(wireTypes(await programs()))
})
it('makes the same of each app with either way to compute', async () => {
  for (const [module, program] of Object.entries(await programs())) {
    const [quick, slow] = [true, false].map(quick => makeApp(program, module, { quick }))
    expect([slow!.kind, slow!.forms], module).toEqual([quick!.kind, quick!.forms])
  }
})
