import { expect, it } from 'vitest'
import type { BatchChanges } from '@chronolog/peer-session'
import { encodeBalance, encodeLedgerCbor, toCbor, toHex, topic } from '@chronolog-ledger/core'
import { LedgerTables } from './tables.js'

type Rows = ReadonlyMap<string, bigint>
const id = (n: number) => new Uint8Array(32).fill(n), wire = (x: unknown) => encodeLedgerCbor(toCbor(x))
/** What the program says of a balance: `who` has `amount` of `asset`. */
const row = (who: number, asset: number, amount: bigint | undefined): BatchChanges['rows'][number] => ({ table: 'balances', key: new Uint8Array([...id(who), ...id(asset)]),
  ...amount !== undefined && { value: wire({ key: [id(who), id(asset)], row: encodeBalance(amount) }) }, labels: new Map(amount === undefined ? [] : [['owner', [id(who)]], ['asset', [id(asset)]]]) })
const parse = (key: string) => key.split('/').map(Number) as [number, number]

/** A source that has every state by its number, and says what it was asked for. */
function source() {
  const states: Rows[] = [new Map()], asked: (readonly [number | null, number])[] = [], done: number[] = [], gone = new Set<number>()
  let at = 0
  const tables = new LedgerTables<number>({
    now: () => at, same: (a, b) => a === b, done: s => { done.push(s) },
    async changes(from, to, take) {
      asked.push([from, to])
      const [old, now] = [from === null ? new Map() as Rows : states[from]!, states[to]!]
      for (const key of new Set([...old.keys(), ...now.keys()])) {
        if (from !== null && gone.has(from)) throw new Error('a part is gone')
        const [who, asset] = parse(key)
        if (old.get(key) !== now.get(key)) take(topic('account', id(who)), { emptied: [], rows: [row(who, asset, now.get(key))] })
      }
      await Promise.resolve()
    },
  })
  const go = (rows: Record<string, bigint>) => { at = states.push(new Map(Object.entries(rows))) - 1 }
  const has = async (labels: Record<string, Uint8Array>) => (await tables.find('balances', labels)).map(({ key, row }) => [key.map(k => toHex(k).slice(0, 2)).join('/'), row])
  return { tables, go, has, asked, done, gone }
}

it('follows each state by what differs, and lets go of the one before', async () => {
  const { go, has, asked, done } = source()
  go({ '1/8': 5n, '1/9': 6n, '2/8': 7n })
  expect(await has({ owner: id(1) })).toEqual([['01/08', 5n], ['01/09', 6n]])
  expect(await has({ asset: id(8) })).toEqual([['01/08', 5n], ['02/08', 7n]])
  expect(await has({ owner: id(1), asset: id(8) })).toEqual([['01/08', 5n]])
  expect(await has({ owner: id(3) })).toEqual([])
  go({ '1/8': 4n, '3/8': 1n, '2/8': 7n })
  expect(await has({ asset: id(8) })).toEqual([['01/08', 4n], ['02/08', 7n], ['03/08', 1n]])
  expect(await has({ asset: id(9) })).toEqual([])
  expect(asked).toEqual([[null, 1], [1, 2]])
  // The same state is taken anew for each question, and only the last one is kept
  expect(done.filter(s => s === 1)).toHaveLength(4)
  expect(done.filter(s => s === 2)).toHaveLength(1)
})

it('begins anew where this device no longer has the state before, and shows nothing half', async () => {
  const { go, has, asked, gone } = source()
  go({ '1/8': 5n, '2/8': 7n })
  await has({})
  go({ '1/8': 5n, '3/8': 1n })
  gone.add(1)
  expect(await has({})).toEqual([['01/08', 5n], ['03/08', 1n]])
  expect(asked).toEqual([[null, 1], [1, 2], [null, 2]])
})

it('answers from what it had after a state it could not read, once it can', async () => {
  let fail = true
  const tables = new LedgerTables<number>({ now: () => 1, same: (a, b) => a === b, done: () => {}, async changes(_from, _to, take) {
    take(topic('account', id(1)), { emptied: [], rows: [row(1, 8, 5n)] })
    if (fail) throw new Error('offline')
  } })
  await expect(tables.find('balances')).rejects.toThrow('offline')
  fail = false
  expect(await tables.find('balances')).toHaveLength(1)
})

it('takes a table of one topic as empty, and leaves those of others', async () => {
  let n = 0
  const parts: [string, BatchChanges][][] = [
    [[topic('account', id(1)), { emptied: [], rows: [row(1, 8, 5n), row(1, 9, 5n)] }], [topic('account', id(2)), { emptied: [], rows: [row(2, 8, 5n)] }]],
    [[topic('account', id(1)), { emptied: ['balances'], rows: [row(1, 9, 2n)] }]]]
  const tables = new LedgerTables<number>({ now: () => ++n, same: () => false, done: () => {}, async changes(_from, to, take) { for (const [t, part] of parts[to - 1]!) take(t, part) } })
  await tables.find('balances')
  expect((await tables.find('balances')).map(({ key, row }) => [toHex(key[0]!).slice(0, 2), toHex(key[1]!).slice(0, 2), row])).toEqual([['01', '09', 2n], ['02', '08', 5n]])
})
