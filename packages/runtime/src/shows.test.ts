import { describe, expect, it } from 'vitest'
import { ShownPart, shownSize, type ShownZk } from '@chronolog-ledger/core'
import { showsOf } from './shows.js'

const id = (b: number) => new Uint8Array(32).fill(b)

describe('ShownPart (self domain + GivenZk) and showsOf', () => {
  it('round-trips ShownPart with ShownFrom.self and optional ShownZk while omitting zk when absent', () => {
    const plain: ShownPart = {
      of: { kind: 'self', domainId: 'sibling' },
      root: id(1),
      throughMs: 123_456n,
      rows: [],
    }
    const plainBytes = ShownPart.encode(plain)
    expect(ShownPart.decode(plainBytes)).toEqual(plain)
    expect(plainBytes.includes(0x7a)).toBe(false) // no "zk" key emitted when absent

    const zk: ShownZk = {
      verifier: 'plonky3/v1',
      shape: 'balance',
      anchorPath: [{ kind: 'text', value: 'tree' }, { kind: 'text', value: 'balances' }],
      depth: 12n,
      listRoot: id(2),
      mark: id(3),
      scope: id(4),
      cohortsMask: 0b101n,
      validAtMinute: 9_000n,
      secretBeforeMinute: 8_000n,
      memberSinceMaxMinute: 0xffff_ffffn,
      least: 250_000n,
      msgKind: 0n,
      to: 0n,
      purpose: id(5),
      taken: [{ kind: 'text', value: 'taker' }],
    }
    const withZk: ShownPart = { ...plain, zk }
    const zkBytes = ShownPart.encode(withZk)
    expect(zkBytes.length).toBeGreaterThan(plainBytes.length)
    expect(ShownPart.decode(zkBytes)).toEqual(withZk)
    expect(shownSize([withZk])).toBeGreaterThan(shownSize([plain]))
  })

  it('sizes sibling-domain and zk shown parts via showsOf', () => {
    // 171-byte Plonky3 statement for shape=balance (code 5), depth=8, priv=1
    const stmt = new Uint8Array(171)
    stmt[0] = 5
    stmt[1] = 8
    stmt[2] = 1
    stmt.set(id(0x11), 3)
    stmt.set(id(0x22), 35)
    stmt.set(id(0x33), 67)
    const view = new DataView(stmt.buffer)
    view.setBigUint64(99, 7n, true)
    view.setUint32(107, 42, true)
    stmt[119] = 100 // least = 100
    stmt.set(id(0x44), 139)

    const size = showsOf({
      rows: [{
        of: ['self', 'other'],
        root: id(0xaa),
        word: null,
        rows: [{ path: ['tree'], taker: ['claim', '1'] }],
        proof: ['zk', 'plonky3/v1', stmt, new Uint8Array([1, 2, 3]), ['tree', 'balances'], new Uint8Array([4]), null],
      } as never],
    })
    expect(size).toBeGreaterThan(250)
  })
})
