import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { runMember } from './committee.js'
import type { LedgerSession } from './ledger-session.js'

/** A session of which only the duties are there. `owed`: since when something is; null: nothing. */
function duties() {
  const told = new Set<() => void>(), calls: string[] = []
  const d = { owed: null as number | null, fails: false, waiting: [] as { readonly id: string; readonly dueMs: number }[], rights: async (): Promise<number | null> => null, calls, change: () => { for (const f of told) f() } }
  const session = {
    nextVoteDueAt: () => d.owed,
    publishVotes: async () => { calls.push('votes'); if (d.fails) throw new Error('disk full'); if (d.owed === null || d.owed > Date.now()) return []; d.owed = null; return [{}] },
    publishBatches: async () => { calls.push('batches'); return [] },
    signRights: async () => { calls.push('rights'); return await d.rights() },
    onChange: (f: () => void) => { told.add(f); return () => told.delete(f) }, onSequence: () => () => {},
  }
  const ledger = {
    session, get rulesStand() { return { waiting: d.waiting } },
    carryOut: async (id: string) => { calls.push('changes'); if (d.fails) throw new Error('disk full'); d.waiting = d.waiting.filter(c => c.id !== id) },
  }
  return { d, ledger: ledger as unknown as LedgerSession, count: (name: string) => calls.filter(c => c === name).length }
}
describe('whoever looks after a ledger', () => {
  beforeEach(() => { vi.useFakeTimers() })
  afterEach(() => { vi.useRealTimers() })
  it('does what is owed soon, however fast changes come', async () => {
    const { d, ledger, count } = duties(), stop = runMember(ledger)
    await vi.advanceTimersByTimeAsync(100)
    const before = count('votes')
    d.owed = Date.now()
    for (let i = 0; i < 4; i++) { d.change(); await vi.advanceTimersByTimeAsync(2) }
    expect([d.owed, count('votes')]).toEqual([null, before + 1])
    await stop()
  })
  it('tries what fails less and less often, tells of it, and does its other duties meanwhile', async () => {
    const { d, ledger, count } = duties(), errors: unknown[] = [], stop = runMember(ledger, { onError: e => errors.push(e) })
    await vi.advanceTimersByTimeAsync(100)
    const before = count('votes')
    Object.assign(d, { owed: Date.now(), fails: true })
    d.change()
    await vi.advanceTimersByTimeAsync(60_000)
    const tries = count('votes') - before
    expect(tries).toBeGreaterThan(15)
    expect(tries).toBeLessThan(25)
    expect(errors).toHaveLength(tries)
    expect(count('batches')).toBe(count('votes'))
    expect(count('rights')).toBe(count('votes'))
    // Once it can be done it is, and the next thing owed waits no longer than ever
    d.fails = false
    await vi.advanceTimersByTimeAsync(5_000)
    expect(d.owed).toBeNull()
    d.owed = Date.now()
    d.change()
    await vi.advanceTimersByTimeAsync(5)
    expect(d.owed).toBeNull()
    await stop()
  })
  it('sees to the rights once an hour where nothing else is due, and to nothing after it was stopped', async () => {
    const { ledger, count, d } = duties(), stop = runMember(ledger)
    await vi.advanceTimersByTimeAsync(10)
    expect(count('rights')).toBe(1)
    await vi.advanceTimersByTimeAsync(3_600_000)
    expect(count('rights')).toBe(2)
    await stop()
    d.owed = Date.now()
    d.change()
    await vi.advanceTimersByTimeAsync(7_200_000)
    expect(count('rights')).toBe(2)
  })
  it('carries a change of the rules out when its notice is over, and tries again an hour later if it could not', async () => {
    const { d, ledger, count } = duties()
    d.waiting = [{ id: 'c', dueMs: Date.now() + 10_000 }]
    const stop = runMember(ledger, { onError: () => {} })
    await vi.advanceTimersByTimeAsync(9_900)
    expect(count('changes')).toBe(0)
    d.fails = true
    await vi.advanceTimersByTimeAsync(200)
    expect(count('changes')).toBe(1)
    d.fails = false
    await vi.advanceTimersByTimeAsync(3_500_000)
    expect(count('changes')).toBe(1)
    await vi.advanceTimersByTimeAsync(100_000)
    expect([count('changes'), d.waiting]).toEqual([2, []])
    await stop()
  })
})
