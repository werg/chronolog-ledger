import { expect, it } from 'vitest'
import { fromHex, toHex, utf8 } from '@chronolog-ledger/core'
import { asset, Desk, DESK_KEY, forDays, type Job, jobsDone, keySigner, newDesk, openJobKey, openJobs, orderJob, paidFor, signTransition, type IntentPlan } from '@chronolog-ledger/kit'
import { loadContract } from './content.js'
import { BFT, onceNo, openLog } from './ordered.fixture.js'
import { beginning, enter, genesisOf } from './testing.js'

it('lets a service that was away find what it is to do, and do it once it is final', async () => {
  const { net, clock, alice, bob, a, b, ref, start } = await openLog(BFT), [from, service] = [keySigner(alice), keySigner(bob)], { bytes, id } = loadContract('jobs')
  const usd = asset(ref, service.principalId, { name: 'usd' })
  await start(genesisOf({ assets: [usd], programs: [bytes], accounts: [{ owner: from.principalId, resourceId: usd.resourceId, amount: 100n }] }))
  let n = 0
  const sent = async (on: typeof a, who: typeof from, plan: IntentPlan) => {
    const signed = signTransition({ ...ref, author: on.author }, { ...plan, once: { id: onceNo(++n) } }, [who])
    expect((await enter(on, signed, { commandId: `n-${n}`, authorTimeMs: ++clock.t })).outcome).toBe('accepted')
    return signed
  }
  const desk = beginning(await sent(a, from, newDesk(id, service.principalId)))
  await sent(a, from, orderJob(desk, Desk.decode((await a.state(desk.thing, DESK_KEY))!), { from: from.principalId, what: utf8('to account 7'), pays: { sum: { resourceId: usd.resourceId, amount: 60n }, until: forDays(7) } }))
  await net.settle()
  // The service knows its desk and nothing else
  const [[name, job]] = [...openJobs(await b.stateOf(desk.thing))] as [[string, Job]], held = paidFor(job, await b.rows({ named: service.principalId }))
  expect([held.length, held[0]!.row.amount]).toEqual([1, 60n])
  const final = await b.readFinal({ kind: 'state', thing: desk.thing, rowKey: openJobKey(fromHex(name)) }, { kind: 'row', rowId: held[0]!.rowId })
  expect(final).toMatchObject({ kind: 'final', answers: [expect.any(Uint8Array), { amount: 60n }] })
  await sent(b, service, jobsDone(desk, service.principalId, [fromHex(name)], [{ held: held[0]!, amount: 60n }]))
  await net.settle()
  expect([openJobs(await a.stateOf(desk.thing)).size, (await a.balances(service.principalId)).get(toHex(usd.resourceId))]).toEqual([0, 60n])
})
