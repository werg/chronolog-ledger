import { readFileSync } from 'node:fs'
import { LEDGER_TOPICS } from '@chronolog-ledger/runtime/topics'
import { expect, it } from 'vitest'

// The page's file is read by its host before any code of the ledger is there, so it spells the topics out
it('the page reserves every topic of a ledger', () => {
  const page = readFileSync(new URL('page/domain.mjs', import.meta.url), 'utf8'), listed = /fromEntries\(\[([^\]]*)\]/.exec(page)![1]!.match(/[a-z]+\/\*/g)
  expect(listed).toEqual([...LEDGER_TOPICS])
})
