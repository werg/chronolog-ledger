import { describe, expect, it } from 'vitest'
import { assetId, Definition, encodeGenesis, GenesisName as N, sha256, toHex, utf8, type GenesisForm } from '@chronolog-ledger/core'
import { bookRow, LedgerState, rulesOf } from '@chronolog-ledger/ledger-program/world'
import { alice, bob, configOf, encode, fixed, oracle, random, Scenario } from './ledger-fixtures.js'

/**
 * What a ledger starts from, as it is written (Spec 05 §4). Lean, the crates in Rust and the modules of a replica get the same bytes, and
 * have to say the same.
 */
interface Place { logId: Uint8Array; domainId: string; creator: Uint8Array }
const HERE: Place = { logId: fixed(1), domainId: 'escrow', creator: alice.principalId }
const CONFIG = configOf(new Scenario('any', {}).binding), BOOK_ROW = bookRow(CONFIG)[3]
type Said = { code: string; root?: string; bookRoot?: string }
function start(all: readonly (readonly [Place, Uint8Array])[]): Said[] {
  const said = oracle('genesis', all.map(([p, g]) => encode([p.logId, p.domainId, p.creator, BOOK_ROW, g]))) as Said[]
  // And so does a replica, which has to have every program too, as the oracles needn't
  expect(all.map(([p, g], i): Said => { const is = LedgerState.start(rulesOf(p, CONFIG), p.creator, g); return is === 'program:none' ? said[i]! : typeof is === 'string' ? { code: is } : { code: 'accepted', root: toHex(is.root), bookRoot: toHex(is.bookRoot) } })).toEqual(said)
  return said
}
const one = (g: Uint8Array | GenesisForm, p = HERE) => start([[p, g instanceof Uint8Array ? g : encodeGenesis(g)]])[0]!
const code = (g: Uint8Array | GenesisForm) => one(g).code

type Resource = NonNullable<GenesisForm['resources']>[number]
const asset = (name: string, more: Partial<Resource> = {}): Resource => ({ salt: sha256(utf8(name)), issuer: alice.principalId, kind: 'fungible', displayDecimals: 0,
  mintedBy: 'issuer', maxSupply: null, metadataDigest: sha256(utf8(name)), ...more })

/** All that a genesis can say, with every name it has. */
const EVERYTHING: GenesisForm = {
  resources: [asset('coin'), asset('art', { issuer: N.creator, kind: 'non-fungible' }), asset('note', { freezer: N.creator, salt: N.log })],
  accounts: [{ owner: N.creator, resourceId: N.resource(0), amount: 105n }, { owner: fixed(8), resourceId: N.resource(0), amount: 7n }, { owner: N.log, resourceId: N.resource(2), amount: 3n },
    ...[fixed(9), fixed(3), N.creator].map(unit => ({ owner: N.creator, resourceId: N.resource(1), unit, amount: 1n }))],
}
/** The same with every name replaced by what it stands for, worked out here. */
function filled<T>(x: T, p: Place): T {
  const says = ([name, i]: readonly (string | number)[]): unknown => {
    switch (name) {
      case 'log': return p.logId
      case 'creator': return p.creator
      default: {
        const { issuer, freezer = null, salt, ...r } = EVERYTHING.resources![i as number]!
        return assetId({ ...r, freezer: walk(freezer), salt: walk(salt), issuerPrincipalId: walk(issuer), originLogId: p.logId, originDomainId: p.domainId } as Definition)
      }
    }
  }
  const walk = (v: unknown): unknown => v instanceof N ? says(v.parts) : v instanceof Uint8Array || v === null || typeof v !== 'object' ? v
    : Array.isArray(v) ? v.map(walk) : Object.fromEntries(Object.entries(v).map(([k, y]) => [k, walk(y)]))
  return walk(x) as T
}

describe('a genesis', () => {
  it('starts the same ledger in every log, with its names filled in', () => {
    const r = random(5), bytes = encodeGenesis(EVERYTHING)
    const places: Place[] = [HERE, ...Array.from({ length: 200 }, (_, i) => ({ logId: sha256(utf8('log ' + i)), creator: sha256(utf8('creator ' + r.below(9))),
      domainId: r.pick(['ledger', 'a', 'L2/main', ('x'.repeat(63) + '/').repeat(3) + 'x'.repeat(64)]) }))]
    const said = start(places.flatMap(p => [[p, bytes], [p, encodeGenesis(filled(EVERYTHING, p))]] as const))
    expect(new Set(said.map(x => x.code))).toEqual(new Set(['accepted']))
    places.forEach((_, i) => expect(said[2 * i]).toEqual(said[2 * i + 1]))
    expect(new Set(said.map(x => x.root)).size).toBe(places.length)
  }, 120_000)

  it('may be empty, and says so in one way', () => {
    expect(code({})).toBe('accepted')
    expect(toHex(encodeGenesis({}))).toBe('a268' + toHex(utf8('accounts')) + '8069' + toHex(utf8('resources')) + '80')
  })

  it('takes the name of a topic for a domain id, with 256 characters and none of 257', () => {
    const LONGEST = ('x'.repeat(63) + '/').repeat(3) + 'x'.repeat(64), at = (domainId: string) => () => one({}, { ...HERE, domainId })
    for (const good of [LONGEST, '0', 'A.b_c/d-e', '/', '.a', '-a', '_a', 'x'.repeat(64)]) expect(at(good)().code).toBe('accepted')
    for (const bad of [LONGEST + 'x', '', '.', '..', 'a/..', './a', ':a', 'a//b', '/a', 'a/', 'x'.repeat(65), 'a b', 'ä', 'a\n']) expect(at(bad), JSON.stringify(bad)).toThrow()
    // The writer in TypeScript, on the same edge
    const { issuer: _, ...a } = asset('a'), described = (originDomainId: string) => () => Definition.encode({ freezer: null, ...a, issuerPrincipalId: fixed(1), originLogId: fixed(1), originDomainId } as Definition)
    expect(described(LONGEST)).not.toThrow()
    expect(described(LONGEST + 'x')).toThrow('domain id')
  })

  it('is refused where a rule is broken', () => {
    const usd = asset('usd'), capped = asset('capped', { mintedBy: 'issuer', maxSupply: 50n }), gold = asset('gold', { mintedBy: 'nobody' }), art = asset('art', { kind: 'non-fungible' })
    const base = { resources: [usd, capped, gold, art] }
    const account = (i: number, amount: bigint, owner = alice.principalId) => ({ owner, resourceId: N.resource(i), amount })
    const unit = (amount = 1n, owner = alice.principalId) => ({ ...account(3, amount, owner), unit: fixed(1) })
    const cases: [string, string, GenesisForm][] = [
      ['a resource twice', 'resource:already_defined', { resources: [usd, usd] }],
      ['units with decimals', 'resource:invalid_descriptor', { resources: [{ ...art, displayDecimals: 1 }] }],
      ['an account twice', 'account:malformed', { ...base, accounts: [account(0, 1n), account(0, 1n)] }],
      ['an account of nothing', 'account:malformed', { ...base, accounts: [account(0, 0n)] }],
      ['an account of a collection', 'supply:wrong_kind', { ...base, accounts: [account(3, 1n)] }],
      ['an account of what nobody defined', 'supply:unknown_resource', { ...base, accounts: [{ owner: N.creator, resourceId: fixed(9), amount: 1n }] }],
      ['an account over the cap', 'supply:too_large', { ...base, accounts: [account(1, 51n)] }],
      ['two accounts over the cap', 'supply:too_large', { ...base, accounts: [account(1, 30n), account(1, 21n, bob.principalId)] }],
      ['a unit of what has none', 'supply:wrong_kind', { ...base, accounts: [{ ...account(0, 1n), unit: fixed(1) }] }],
      ['two of a unit', 'account:malformed', { ...base, accounts: [unit(2n)] }],
      ['a unit in two accounts', 'account:malformed', { ...base, accounts: [unit(), unit(1n, bob.principalId)] }],
      ['accounts that sum to 2^128', 'supply:too_large', { ...base, accounts: [account(0, 2n ** 128n - 1n), account(0, 1n, bob.principalId)] }],
      ['accounts that sum over 2^256', 'supply:too_large', { ...base, accounts: [account(0, 2n ** 256n - 1n), account(0, 1n, bob.principalId)] }],
    ]
    const said = start(cases.map(([, , g]) => [HERE, encodeGenesis(g)]))
    expect(cases.map(([name], i) => [name, said[i]!.code])).toEqual(cases.map(([name, code]) => [name, code]))
    expect(code(base)).toBe('accepted')
  }, 60_000)

  it('is malformed if it says anything else, or in another way', () => {
    const text = (s: string) => toHex(encode(s)), form = (parts: Record<'accounts' | 'resources', string>) =>
      Uint8Array.from(Buffer.from('a2' + (['accounts', 'resources'] as const).map(k => text(k) + parts[k]).join(''), 'hex'))
    const none = { accounts: '80', resources: '80' }, tag = 'da4c454447', name = (...parts: (string | number)[]) => tag + toHex(encode(parts))
    /** A resource with `hex` for its freezer. */
    const [before, after] = toHex(encodeGenesis({ resources: [asset('a', { freezer: fixed(0xee) })] })).split(toHex(encode(fixed(0xee)))) as [string, string]
    const data = (hex: string) => Uint8Array.from(Buffer.from(before + hex + after, 'hex'))
    const good = [data('f6'), data(name('log')), data(name('creator')), data(toHex(encode(fixed(7))))]
    expect(good.map(code)).toEqual(good.map(() => 'accepted'))
    const bad: [string, Uint8Array][] = [
      ['nothing', new Uint8Array()], ['another value', encode([])], ['a byte more', Uint8Array.from([...form(none), 0])], ['a field less', encode({ accounts: [] })],
      ['a list whose length takes more bytes than it needs', form({ ...none, accounts: '9800' })], ['a part that ends early', form({ ...none, resources: '81' })],
      ['another tag', data('c100')], ['the tag in more bytes', data('db000000004c454447' + toHex(encode(['log'])))], ['a name that is none', data(name('domain'))],
      ['a name around another value', data(tag + '00')], ['a name with too much', data(name('log', 0))], ['a name with too little', data(name('resource'))],
      ['a resource that is not there yet', data(name('resource', 0))], ['a name in a name', data(tag + '81' + name('log'))], ['a name for a key', data('a1' + name('log') + 'f6')],
      ['keys in another order', data('a2' + text('b') + 'f6' + text('a') + 'f6')], ['a number in more bytes than it needs', data('1801')], ['a negative number', data('20')], ['a fraction', data('f93c00')],
      ['a value that is too deep', data('81'.repeat(40) + 'f6')],
      ['an issuer that is a resource', encodeGenesis({ resources: [asset('a'), asset('b', { issuer: N.resource(0) })] })],
      ['an id of 31 bytes', encodeGenesis({ accounts: [{ owner: new Uint8Array(31), resourceId: fixed(1), amount: 1n }] })],
    ]
    const said = start(bad.map(([, g]) => [HERE, g]))
    expect(bad.map(([name], i) => [name, said[i]!.code])).toEqual(bad.map(([name]) => [name, 'genesis:malformed']))
  }, 60_000)

  it('is read alike whatever is changed in it', () => {
    const bytes = encodeGenesis(EVERYTHING), r = random(11)
    const changed = Array.from({ length: 2000 }, () => {
      const out = Uint8Array.from(bytes), at = r.below(out.length)
      if (r.chance(0.2)) return out.slice(0, at)
      out[at] = r.chance(0.5) ? out[at]! ^ 1 << r.below(8) : r.below(256)
      return out
    })
    const codes = start(changed.map(g => [HERE, g])).map(x => x.code)
    expect(new Set(codes).size).toBeGreaterThan(3)
    expect(codes.filter(c => c === 'accepted').length).toBeGreaterThan(50)
  }, 120_000)

  // Only written here: Lean takes a minute to read that many
  it('may hold more accounts than a call takes arguments', () => {
    const accounts = Array.from({ length: 20_000 }, (_, i) => ({ owner: sha256(utf8('account ' + i)), resourceId: N.resource(0), amount: 1n }))
    expect(encodeGenesis({ resources: [asset('coin')], accounts }).length).toBeGreaterThan(20_000 * 32)
  })
})
