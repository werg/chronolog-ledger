import { codec, sha256, utf8, type RowTerms } from '@chronolog-ledger/core'
import { signStatement, type Taking } from '@chronolog-ledger/kit'
import { alice, answer, bob, bySort, coin, encode, fixed, give, has, LEDGER, makeUnit, obedient, Scenario, shownRows, SIGNERS, tell, times, type Keeps, type Plan, type StepOptions } from './ledger-fixtures.js'
import { NO_PROGRAM, nothing } from './ledger-scenarios.js'

/**
 * Entries that nobody would send, made to take a replica as much as it can for what they count: each at its limit in one thing. What they come to
 * is beside the point, but every engine must agree on it. Whoever finds one that takes more for what it counts puts it here, and `work.test.ts` says
 * what that asks for. What a contract does is metered apart, so here one only makes the rules and the book read and write much.
 */
const ids = (name: string, n: number) => times(n, i => sha256(utf8(name + ' ' + i))).sort(bySort)
/** Ids that differ only at their ends. */
const close = (n: number, b = 9) => times(n, i => { const x = fixed(b); new DataView(x.buffer).setUint32(28, i); return x })
type Edit = NonNullable<StepOptions['edit']>
const branched = (s: Scenario) => (name: string, plan: Plan, o: StepOptions | Edit = {}) => { const b = s.branch(name); b.run(name, plan, null, typeof o === 'function' ? { edit: o } : o); return b }

// ---- Accounts and supplies ----
function accounts(): Scenario[] {
  const money = times(16, i => coin(alice, 'money ' + i)), art = times(16, i => coin(alice, 'art ' + i, { kind: 'non-fungible' })), s = new Scenario('accounts', { assets: [...money, ...art], accounts: [alice, bob].flatMap(p => money.map(d => has(p, d, 100n))) })
  const at = branched(s)
  return [
    at('nothing at all', nothing), at('everybody signs', { signers: SIGNERS.map(x => x.principalId) }),
    at('64 accounts', { takes: times(32, i => give([alice, bob][i % 2]!, money[i >> 1]!, 1n, ids('someone', 32)[i]!)) }),
    at('32 takes from one account to one other', { takes: times(32, () => give(alice, money[0]!, 1n, bob)) }),
    at('one more than it has, at the last of 32', { takes: times(32, i => give(alice, money[0]!, i < 31 ? 3n : 8n, bob)) }),
    at('32 units made', { takes: times(32, i => makeUnit(art[i % 16]!, i, alice)) }),
    at('8 definitions', { ...nothing, definitions: times(8, i => coin(alice, 'more ' + i).definition) }),
  ]
}
/** Deals (Spec 17 §2) of as many takes, and with terms as long, as there may be. */
function deals(): Scenario[] {
  const money = times(16, i => coin(alice, 'money ' + i)), accounts = [alice, bob].flatMap(s => money.map(d => has(s, d, 10n ** 30n)))
  const s = new Scenario('deals', { assets: money, accounts })
  const long = (of: Uint8Array, least: bigint): RowTerms => ({ by: { kind: 'one', principalId: alice.principalId }, of, per: 2n ** 127n, from: 0n, only: { kind: 'one', principalId: alice.principalId }, bound: true, least, until: { kind: 'day', number: 2n ** 64n - 1n } })
  // Each form differs from the others only at its end, so that telling them apart takes all of it
  const form = (i: number) => long(money[0]!.resourceId, 2n ** 100n + BigInt(i)), of = (i: number) => money[i % 16]!.resourceId
  const lay = (name: string, on: Scenario) => on.run(name, { takes: times(32, i => give(alice, money[i % 16]!, 10n ** 20n, alice, { laid: { terms: { ...long(of(i + 1), 1n), only: null, by: null, bound: false }, form: form(i) } })) }).rows
  const branch = (name: string, f: (b: Scenario) => void) => { const b = s.branch(name); f(b); return b }
  const from = (rowId: Uint8Array, i: number) => ({ rowId, resourceId: of(i) })
  const buy = (rows: readonly Uint8Array[], wants: number): Plan => ({ takes: times(32, (i): Taking => i < 16
    ? { from: from(rows[i]!, i), amount: 1n, by: bob.principalId, to: bob.principalId }
    : { from: { owner: bob.principalId, resourceId: of(i - 15) }, amount: 1n, by: bob.principalId, to: alice.principalId, laid: { terms: form(i - 16), form: null } }),
    wants: times(wants, i => ({ by: bob.principalId, of: of(i), amount: 1n })) })
  return [
    branch('32 rows laid', b => { lay('32 rows laid', b) }),
    branch('16 rows bought in 16 forms', b => { b.run('bought', buy(lay('laid', b), 16), null) }),
    branch('16 rows bought and one want too much', b => { const p = buy(lay('laid', b), 16); b.run('bought', { ...p, wants: [...p.wants!.slice(1), { ...p.wants![15]!, amount: 2n }] }, null) }),
    branch('32 rows taken back', b => { const rows = lay('laid', b); b.run('back', { takes: rows.map((id, i) => ({ from: from(id, i), amount: 10n ** 20n, by: alice.principalId, to: alice.principalId })) }, null) }),
    branch('32 takes from one row, each laid again', b => { const [row] = lay('laid', b); b.run('again', { takes: times(32, i => ({ from: from(row!, 0), amount: 1n, by: alice.principalId, to: bob.principalId, laid: { terms: form(i), form: form(i + 1) } })) }, null) }),
    branch('32 payments to and fro', b => { b.run('to and fro', { takes: times(32, i => { const [x, y] = i < 16 ? [alice, bob] : [bob, alice]; return give(x, money[i % 16]!, 5n, y) }) }, null) }),
    branch('32 rows that are not there', b => { b.run('not there', { takes: ids('row', 32).map((id, i) => ({ from: from(id, i), amount: 1n, by: alice.principalId, to: alice.principalId })) }, null) }),
  ]
}

// ---- Contracts ----
function contracts(): Scenario[] {
  const all = ids('thing', 16), keys = times(16, i => Uint8Array.from([...new Uint8Array(63).fill(7), i])), money = times(4, i => coin(alice, 'money ' + i)), full = new Uint8Array(4096).fill(9)
  const s = new Scenario('contracts', { assets: money, standing: all.map(at => ({ at, program: obedient.id, state: keys.slice(0, 4).map(key => [key, full] as const) })), accounts: all.flatMap(t => money.map(m => has(t, m, 100n))) })
  const at = branched(s), some = (n: number) => all.slice(0, n), reads = (i: number) => keys.slice(0, 4).map(key => ({ at: all[(i + 1) % 16]!, key })), keeps: Keeps = keys.slice(0, 4).map(key => [key, full.slice(0, 4000)]), long = new Uint8Array(16 << 10), statement = (n: number) => signStatement(LEDGER, fixed(n), codec.value, { tag: 'bytes', value: new Uint8Array(4000) }, SIGNERS)
  const terms: RowTerms = { by: { kind: 'one', principalId: alice.principalId }, of: money[0]!.resourceId, per: 2n ** 127n, from: 0n, only: null, bound: true, least: 1n, until: { kind: 'day', number: 9n } }
  return [
    at('16 asked', { asks: some(16).map(t => tell(t)) }),
    at('16 asked that are each told 4 full rows of another', { asks: some(16).map((t, i) => tell(t, {}, { reads: reads(i) })) }),
    at('16 asked that each write 4 rows of 4,000 bytes', { asks: some(16).map(t => tell(t, {}, { keeps })) }),
    at('16 asked, each told 16 KiB', { asks: some(16).map(t => tell(t, {}, { input: long })) }),
    at('16 asked beside 16 statements', { asks: some(16).map(t => tell(t)), statements: times(16, statement) }),
    at('16 asked beside 32 takes with terms', { asks: some(16).map(t => tell(t)), takes: times(32, i => give(tell(all[i % 16]!), money[i >> 4]!, 1n, all[i % 16]!, { laid: { terms, form: terms } })) }),
    at('16 that begin', { ...nothing, asks: times(16, () => tell(null)) }),
    at('one that lays 16 rows and pays 16', { takes: [...times(16, () => give(tell(all[0]!), money[0]!, 1n, all[0]!, { laid: { terms, form: terms } })), ...times(16, i => give(tell(all[0]!), money[1]!, 1n, ids('someone', 16)[i]!))] }),
    at('one that answers with 128 KiB', { asks: [tell(all[0]!, {}, { input: answer({ gives: times(140, () => ({ row: 0, amount: 1n, to: { kind: 'one', principalId: fixed(1) }, laid: null, owed: false })) }) })] }),
    // As much of another log as it can pay for: each of the 16 is given all of it. An entry has 16 parts of 64 rows, whose values have 4 KiB at most
    ...[[16, 64, 20], [2, 64, 1_100], [1, 40, 4_096], [16, 0, 0]].map(([parts, rows, size]) =>
      at(`16 asked, each shown ${parts} times ${rows} rows of ${size} bytes`, { asks: some(16).map(t => tell(t)), shown: times(parts!, i => shownRows(rows!, size!, i)) })),
    at('1,024 rows of another log for nobody', { ...nothing, shown: times(16, i => shownRows(64, 200, i)) }),
    at('16 that say nothing', { asks: some(16).map(t => tell(t, {}, { input: Uint8Array.of(0) })) }),
    at('16 of a program that nobody has', { ...nothing, asks: times(16, () => tell(null, {}, { program: NO_PROGRAM })) }),
    at('16 asked that each bring 60 KiB', { asks: some(16).map((t, i) => tell(t, {}, { brings: new Uint8Array(60 << 10).fill(i) })) }),
  ]
}

// ---- Bytes ----
function bytes(): Scenario[] {
  const s = new Scenario('bytes', {}), MIB = 1 << 20, at = branched(s)
  const raw = (name: string, payload: Uint8Array) => { const b = s.branch(name); b.add(name, payload, 'codec:invalid_cbor@1'); return b }
  const asking = { program: fixed(1), first: null, input: new Uint8Array(), brings: null, reads: [], pays: [], lays: 0, fuel: 0, maxGives: null, forSigners: null }
  const long = signStatement(LEDGER, fixed(5), codec.value, { tag: 'bytes', value: new Uint8Array(4000) }, [alice])
  return [
    raw('a mebibyte that is no entry', encode(times(MIB / 9 | 0, () => 2n ** 60n)).slice(0, MIB)),
    at('a mebibyte that is no statement', nothing, { statements: [encode(new Uint8Array(MIB - 20_000))] }),
    at('a mebibyte of signers', nothing, { tamper: e => ({ ...e, deal: { ...e.deal, signers: close(MIB / 34 - 600 | 0) } }) }),
    at('a mebibyte of rows', nothing, b => { b.rows = close(MIB / 60 | 0).map(rowId => ({ kind: 'row', rowId })) }),
    at('a mebibyte of statements that are named', nothing, b => { b.statements = close(MIB / 34 - 600 | 0) }),
    at('a mebibyte of asks', nothing, b => { b.asks = close(MIB / 175 | 0).map(at => ({ ...asking, at })) }),
    at('a mebibyte of keys of one ask', nothing, b => { b.asks = [{ ...asking, at: fixed(1), reads: close(MIB / 90 | 0).map(key => ({ at: fixed(2), key })) }] }),
    at('a mebibyte of what is wanted of a thing', nothing, b => { b.asks = [{ ...asking, at: fixed(1), input: new Uint8Array(MIB - 20_000) }] }),
    at('16 statements', { ...nothing, statements: times(16, i => signStatement(LEDGER, fixed(i), codec.value, { tag: 'bytes', value: new Uint8Array(4000) }, SIGNERS)) }),
    at('statements of a mebibyte', { ...nothing, statements: [{ ...long, core: { ...long.core, payload: encode(new Uint8Array(MIB - 20_000)) } }] }),
  ]
}

export const badTransactions = (): Scenario[] => [...accounts(), ...deals(), ...contracts(), ...bytes()]
