import { expect, it } from 'vitest'
import { runMembershipDemo } from './membership-demo.js'

it('costs a member nothing and a stranger the work, and becomes final while nobody asks for a vote', async () => {
  const { member, stranger, till, bob, sam, problems } = await runMembershipDemo()
  expect(member).toBe(0n)
  expect(stranger).toBeGreaterThan(0n)
  expect({ till, bob, sam }).toEqual({ till: stranger, bob: 1_000_012n, sam: 1_000_000n - 7n - stranger })
  expect(problems).toEqual([])
}, 60_000)
