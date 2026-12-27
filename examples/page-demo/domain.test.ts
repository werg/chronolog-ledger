import { readFileSync } from 'node:fs'
import { notaryPolicy } from '@chronolog-ledger/runtime'
import { ledgerSettings } from '@chronolog-ledger/runtime/topics'
import { expect, it } from 'vitest'

// The page's file is read by its host before any code of the ledger is there, so it spells out what that would say
it('the page sets for its ledger what a ledger needs', () => {
  const page = readFileSync(new URL('page/domain.ts', import.meta.url), 'utf8'), said = /^export const settings = <Order>(\(order): Order(\) => \(\{.*\}\))$/mu.exec(page)!, order = notaryPolicy('ab'.repeat(32))
  const settings = new Function(`return ${said[1]}${said[2]}`)() as (by: typeof order) => unknown
  expect(settings(order)).toEqual(ledgerSettings(order))
})
