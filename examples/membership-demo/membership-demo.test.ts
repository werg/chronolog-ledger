import { expect, it } from 'vitest'
import { runMembershipDemo } from './membership-demo.js'

it('takes what members and somebody from outside enter, and all of it becomes final while nobody asks for a vote', async () => {
  expect(await runMembershipDemo()).toEqual({ bob: 1_000_012n, sam: 999_993n, problems: [] })
}, 60_000)
