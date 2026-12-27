import { expect, it } from 'vitest'
import { ledgerConfig, LedgerConfig, memberId, topic, type Fees, type LedgerRules } from '@chronolog-ledger/core'
import { startRows } from '@chronolog-ledger/kit/testing'
import { LedgerState, MODULE } from '@chronolog-ledger/ledger-program/world'
import { dave, fixed, LEDGER } from './ledger-fixtures.js'
import { world } from './ledger-scenarios.js'

/** What a member can ask about their share. How entries pay is in `fee-scenarios.ts`, and a session that does it by itself in `packages/runtime/src/fees.test.ts`. */
const DAY = 86_400_000n
const word = (...ns: bigint[]) => { const out = new Uint8Array(8 * ns.length), view = new DataView(out.buffer); ns.forEach((n, i) => view.setBigUint64(8 * i, n, true)); return out }
/** Which seat a device has, and until when. */
const seat = (number: number, until: bigint) => { const out = new Uint8Array(12), view = new DataView(out.buffer); view.setUint32(0, number, true); view.setBigUint64(4, until, true); return out }

it('says what a member still has for nothing, and since when a device is known', () => {
  const w = world(), of = topic('member', memberId(7)), none = new Uint8Array()
  const state = LedgerState.from(startRows(w.genesis)).with([topic('account', dave.principalId), 'seat', none, seat(7, 12n * DAY)], [topic('account', dave.principalId), 'agreed', none, word(5n, 0b10111n)], [of, 'work', none, word(10n, 300n)])
  const fees: Fees = { to: fixed(43), asset: w.usd.resourceId, price: 1n, share: { units: 1_000n, lastsMs: 3n * DAY, audience: 'writer', windowMs: DAY } }
  const rules = (f: Fees | null): LedgerRules => ({ logId: LEDGER.logId, domainId: LEDGER.domainId, module: MODULE, config: LedgerConfig.encode(ledgerConfig({ fees: f, maxFuel: 4_000_000n, programs: 'open', checkable: null })) })
  const share = (nowMs: bigint, seat = 7, device = dave.principalId, f: Fees | null = fees) => state.ask(rules(f), [{ kind: 'share', seat, nowMs, device }])[0]
  expect(share(10n * DAY + 5n)).toEqual({ left: 700n, again: 11n * DAY, until: 12n * DAY })
  // The next window begins whole, and nothing of the last one is kept
  expect(share(11n * DAY)).toEqual({ left: 1_000n, again: 12n * DAY, until: 12n * DAY })
  expect(share(10n * DAY, 7, fixed(9))).toEqual({ left: 700n, again: 11n * DAY, until: null })
  expect(share(10n * DAY, 8)).toEqual({ left: 1_000n, again: 11n * DAY, until: null })
  expect(share(10n * DAY, 7, dave.principalId, { ...fees, share: null })).toBe(null)
  expect(share(10n * DAY, 7, dave.principalId, null)).toBe(null)
  // Under which number somebody signs next for the entry of another key
  expect(state.ask(rules(fees), [{ kind: 'agreed', owner: dave.principalId }, { kind: 'agreed', owner: fixed(9) }])).toEqual([5n, 0n])
})
